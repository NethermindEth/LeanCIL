#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../Extractor/InitializationNames.cs

using Nethermind.LeanCIL;
using Home = Nethermind.LeanCIL.InitializationNames.Home;

// An initialization assumption binds to the one pinned assembly that declares the named type.
Home app = new("App, Version=1.0.0.0", "App", true, ["App.Seeded"]);
Home lib = new("Lib, Version=1.0.0.0", "Lib", false, ["Lib.Limits"]);

Bound("App.Seeded", [app, lib], "App, Version=1.0.0.0", "App.Seeded");
Bound("Lib.Limits, Lib", [app, lib], "Lib, Version=1.0.0.0", "Lib.Limits");

// Two pinned assemblies with one simple name would each match the qualified name; the full identity tells them apart.
Home libTwo = new("Lib, Version=2.0.0.0", "Lib", false, ["Lib.Limits"]);
Rejected("same simple name", "Lib.Limits, Lib", [app, lib, libTwo], "more than one pinned assembly");
Bound("Lib.Limits, Lib, Version=2.0.0.0", [app, lib, libTwo], "Lib, Version=2.0.0.0", "Lib.Limits");
// A selected type spelled like a qualified name must not stand in for the reference's type.
Rejected("selected name with separator", "Lib.Limits, Lib",
    [new("App, Version=1.0.0.0", "App", true, ["Lib.Limits, Lib"]), lib], "whose name holds");
Rejected("unqualified reference type", "Lib.Limits", [app, lib], "must name a type with a static constructor");
Rejected("type without a static constructor", "Lib.Other, Lib", [app, lib], "must name a type");

static void Bound(string name, Home[] homes, string identity, string type)
{
    if (InitializationNames.Resolve(name, homes) != new InitializationNames.Target(identity, type))
        throw new InvalidOperationException("Initialization assumption bound to the wrong assembly: " + name);
    Console.WriteLine("PASS initialization assumption bound: " + name);
}

static void Rejected(string label, string name, Home[] homes, string marker)
{
    try
    {
        _ = InitializationNames.Resolve(name, homes);
    }
    catch (InvalidDataException error) when (error.Message.Contains(marker, StringComparison.Ordinal))
    {
        Console.WriteLine("PASS initialization assumption rejected: " + label);
        return;
    }
    throw new InvalidOperationException("Initialization assumption was not rejected: " + label);
}
