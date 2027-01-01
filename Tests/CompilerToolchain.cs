using System.Text.Json;

partial class Program
{
    static readonly string[] CorpusCompilerVersions = ["4.14.0", "5.0.0", "5.9.0"];
    static string LatestPinnedCompilerVersion => CorpusCompilerVersions[^1];
    const string CorpusReferenceVersion = "11.0.0";

    sealed record CompilerToolchain(string Packages, string References);

    /// <summary>
    /// Restores the compilers of `versions` in the folder of `fixture`. Fixtures can run at the same time, and a
    /// restore removes its assets file before it writes the new one, so no two of them may share a folder.
    /// </summary>
    static CompilerToolchain RestoreCompilerToolchain(string fixture, string[]? versions = null)
    {
        var directory = Path.Combine(At("artifacts/CompilerToolchain"), fixture);
        Directory.CreateDirectory(directory);
        var project = Path.Combine(directory, "Inputs.csproj");
        var packageVersions = string.Join(';',
            (versions ?? CorpusCompilerVersions).Select(version => "[" + version + "]"));
        File.WriteAllText(project, $$"""
            <Project Sdk="Microsoft.NET.Sdk">
              <PropertyGroup><TargetFramework>net11.0</TargetFramework></PropertyGroup>
              <ItemGroup>
                <PackageDownload Include="Microsoft.Net.Compilers.Toolset"
                  Version="{{packageVersions}}" />
                <PackageDownload Include="Microsoft.NETCore.App.Ref" Version="[{{CorpusReferenceVersion}}]" />
              </ItemGroup>
            </Project>
            """);
        Run(["dotnet", "restore", project]);
        using var assets = JsonDocument.Parse(File.ReadAllText(Path.Combine(directory, "obj/project.assets.json")));
        var packages = assets.RootElement.GetProperty("packageFolders").EnumerateObject().First().Name;
        return new(packages,
            Path.Combine(packages, "microsoft.netcore.app.ref", CorpusReferenceVersion, "ref/net11.0"));
    }
}
