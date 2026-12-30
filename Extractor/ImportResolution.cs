using System.Text;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

internal sealed class ImportResolution : IDisposable
{
    // A discovered sidecar is read only when a call site needs its library, so unused sidecars need no pins.
    internal sealed record Source(string SidecarPath, string ImplementationPath, string ExpectedSha256, string ExpectedInterfaceDigest, bool Discovered = false);
    internal sealed record Binding(int Slot, string Identity, string ImplementationPath, string ImplementationSha256,
        string SidecarPath, string SidecarSha256, string InterfaceDigest, string ContractConstant,
        string ClosureDigest, string Signature, int ParameterCount, bool ReturnsValue, string Profile, string ContractKind,
        string? CertificationTheorem, string? CertificationStatement, string? CertificationStatementDigest,
        string? CertificationAssumption, AssumedContract[] AssumedContracts, bool IsReferenceAssembly,
        StaticIdentityRecord[] StaticIdentities, InitializationAssumption[] InitializationAssumptions,
        string? DefinitionSignature, string[] TypeArguments, ContractMethodSignature? TypedSignature,
        ContractLayout[] PublishedLayouts, ContractLayout[] ActualLayouts, string ComputedLayouts,
        [property: System.Text.Json.Serialization.JsonIgnore(
            Condition = System.Text.Json.Serialization.JsonIgnoreCondition.WhenWritingNull)]
        LocalSlot? Local = null,
        [property: System.Text.Json.Serialization.JsonIgnore] ExternalEffects.Target? Effect = null);

    /// <summary>A caller-selected slot after the published and local imports. A handler supplies no contract.</summary>
    internal sealed record CallerBinding(int Index, string Identity, string Member, string? ContractConstant,
        int ParameterCount, bool ReturnsValue, bool HasThis, ExternalEffects.Target? Effect);

    /// <summary>
    /// The definition token and receiver of a method of an extracted assembly whose assumed contract stands in for its
    /// body; such a binding has no sidecar, and its implementation is the pinned assembly that defines the method.
    /// `Dispatched` holds when a `callvirt` may reach an override, whose body a proof of the method does not cover.
    /// </summary>
    internal sealed record LocalSlot(int Token, bool HasThis, bool Dispatched);
    sealed record Library(Source Source, ContractInterface Interface, string SidecarSha256, ModuleDefinition Module)
    {
        // Read validates uniqueness before a library and its indexes can be published.
        internal Dictionary<string, ContractExport> Exports { get; } =
            Interface.Exports.ToDictionary(export => export.Identity, StringComparer.Ordinal);
        internal Dictionary<(string Identity, string Profile), ContractCertification> Certifications { get; } =
            Interface.Certifications.ToDictionary(record => (record.Identity, record.Profile));
    }
    readonly record struct ValidatedMetadata(ContractLayout[] ActualLayouts, string ComputedLayouts);
    internal sealed record Node(string AssemblyIdentity, string ImplementationSha256, string InterfaceDigest,
        string SidecarPath, string ImplementationPath, string ExpectedInterfaceDigest, bool IsReferenceAssembly,
        ContractDependency[] Dependencies);
    readonly List<Library> libraries = [];
    readonly Dictionary<string, Library> librariesByIdentity = new(StringComparer.Ordinal);
    readonly HashSet<string> simpleNames = new(StringComparer.Ordinal);
    readonly Dictionary<(string Identity, string Profile), int> implementationState = [];
    readonly Dictionary<(string Identity, string Profile), ValidatedMetadata> validatedMetadata = [];
    readonly HashSet<string>? allowedDependencies;
    readonly string? validatingAssembly;
    readonly bool ownsLibraries = true;
    readonly PinnedAssemblies? identityOwner;
    readonly HashSet<Library> used = [];
    readonly Dictionary<string, Source> discovered = new(StringComparer.Ordinal);
    readonly List<Binding> bindings = [];
    readonly Dictionary<string, int> bindingSlots = new(StringComparer.Ordinal);
    readonly Dictionary<Instruction, int> sites = [];
    readonly Dictionary<string, TypeDefinition> localLayouts = new(StringComparer.Ordinal);
    readonly List<CallerBinding> callerBindings = [];
    readonly Dictionary<string, int> callerSlots = new(StringComparer.Ordinal);
    readonly Dictionary<Instruction, int> callerSites = [];
    AssumedContracts? assumed;
    internal IReadOnlyList<Binding> Bindings => bindings;
    internal IReadOnlyList<CallerBinding> CallerBindings => callerBindings;
    internal IEnumerable<CallerBinding> InterfaceBindings =>
        callerBindings.Where(binding => binding.ContractConstant is not null);
    internal bool HasContracts => bindings.Count != 0 || InterfaceBindings.Any();
    internal int SlotCount => bindings.Count + callerBindings.Count;
    internal ExternalEffects? Effects { get; init; }

    readonly HashSet<MethodDefinition> monitorCallers = [];
    internal bool MonitorOperand(Instruction site) =>
        callerSites.TryGetValue(site, out int index) && callerBindings[index].Effect?.Monitor == true;

    /// <summary>Only the method containing the admitted call can use a lock object as an argument or local.</summary>
    internal bool UsesMonitor(MethodDefinition method) => monitorCallers.Contains(method);

    internal IEnumerable<ExternalEffects.Descriptor> EffectBindings()
    {
        foreach (var binding in bindings)
            if (binding.Effect is { } effect)
                yield return effect.Describe(binding.Slot, binding.Identity, binding.ContractConstant);
        foreach (var binding in callerBindings)
            if (binding.Effect is { } effect)
                yield return effect.Describe(bindings.Count + binding.Index, binding.Identity,
                    binding.ContractConstant);
    }

    /// <summary>The interface member contracts the caller assumes, from `--assume-interface-contract`.</summary>
    internal InterfaceAssumptions Interfaces { get; init; } = new();
    internal Node[] Nodes => libraries.OrderBy(library => library.Interface.AssemblyIdentity, StringComparer.Ordinal)
        .Select(library => new Node(library.Interface.AssemblyIdentity, library.Interface.ImplementationSha256,
            library.Interface.InterfaceDigest, Path.GetFullPath(library.Source.SidecarPath),
            Path.GetFullPath(library.Source.ImplementationPath), library.Source.ExpectedInterfaceDigest,
            library.Interface.IsReferenceAssembly, library.Interface.Dependencies)).ToArray();

    internal ImportResolution(IEnumerable<Source> sources)
    {
        identityOwner = PinnedAssemblies.Active;
        try
        {
            foreach (Source source in sources)
            {
                if (source.Discovered) discovered[Path.GetFileName(source.SidecarPath)[..^".leancil.contracts".Length]] = source;
                else Load(source);
            }
            ValidateGraph();
        }
        catch { Dispose(); throw; }
    }

    void Load(Source source)
    {
                byte[] sidecar = File.ReadAllBytes(source.SidecarPath);
                ContractInterface contract = ContractInterface.Read(sidecar);
                byte[] implementation = File.ReadAllBytes(source.ImplementationPath);
                string actual = ContractInterface.Hash(implementation);
                if (!ContractInterface.Digest(source.ExpectedSha256))
                    throw new InvalidDataException("Import requires an independently supplied SHA-256: --import-sha256 Lib=<hex>.");
                if (actual != source.ExpectedSha256)
                    throw new InvalidDataException($"Import implementation SHA-256 mismatch: expected {source.ExpectedSha256}, actual {actual}.");
                if (actual != contract.ImplementationSha256)
                    throw new InvalidDataException($"Import certified SHA-256 mismatch: expected {contract.ImplementationSha256}, actual {actual}.");
                if (!ContractInterface.Digest(source.ExpectedInterfaceDigest))
                    throw new InvalidDataException("Import requires an independently supplied interface digest: --import-interface-sha256 Lib=<hex>.");
                if (source.ExpectedInterfaceDigest != contract.InterfaceDigest)
                    throw new InvalidDataException($"Import interface SHA-256 mismatch: expected {source.ExpectedInterfaceDigest}, actual {contract.InterfaceDigest}.");
                ModuleDefinition module = StaticData.ReadModule(implementation);
                try
                {
                    bool referenceAssembly = module.Assembly.CustomAttributes.Any(attribute =>
                        attribute.AttributeType.FullName == "System.Runtime.CompilerServices.ReferenceAssemblyAttribute");
                    if (referenceAssembly && !contract.IsReferenceAssembly)
                        throw new InvalidDataException("Import reference assembly flag mismatch; reference assemblies are authoring-only.");
                    if (module.Assembly.Name.FullName != contract.AssemblyIdentity)
                        throw new InvalidDataException("Import assembly identity mismatch.");
                    if (module.Mvid != contract.Mvid)
                        throw new InvalidDataException("Import implementation MVID mismatch.");
                    string? framework = module.Assembly.CustomAttributes.SingleOrDefault(attribute =>
                        attribute.AttributeType.FullName == "System.Runtime.Versioning.TargetFrameworkAttribute")?.ConstructorArguments.Single().Value as string;
                    if (framework != contract.TargetFramework || framework != ".NETCoreApp,Version=v11.0")
                        throw new InvalidDataException("Import target framework mismatch.");
                    Library? existing = librariesByIdentity.GetValueOrDefault(contract.AssemblyIdentity);
                    if (existing is not null)
                    {
                        if (existing.Interface.ImplementationSha256 != contract.ImplementationSha256)
                            throw new InvalidDataException("Conflicting contract dependency implementation hashes: " + contract.AssemblyIdentity);
                        if (existing.Interface.InterfaceDigest != contract.InterfaceDigest || existing.SidecarSha256 != ContractInterface.Hash(sidecar))
                            throw new InvalidDataException("Conflicting contract dependency interface or certification: " + contract.AssemblyIdentity);
                        module.Dispose();
                        return;
                    }
                    if (simpleNames.Contains(module.Assembly.Name.Name))
                        throw new InvalidDataException("Ambiguous import assembly simple name: " + module.Assembly.Name.Name);
                    var library = new Library(source, contract, ContractInterface.Hash(sidecar), module);
                    var pinned = identityOwner ?? throw new InvalidDataException(
                        "Import identity without a pinned module context");
                    PlatformSignatures.Validate(implementation);
                    pinned.RegisterIdentityImage(module, implementation);
                    libraries.Add(library);
                    librariesByIdentity.Add(contract.AssemblyIdentity, library);
                    simpleNames.Add(module.Assembly.Name.Name);
                }
                catch
                {
                    identityOwner?.UnregisterIdentityImage(module);
                    module.Dispose();
                    throw;
                }
    }

    void ValidateGraph()
    {
        for (int index = 0; index < libraries.Count; index++)
            foreach (ContractDependency dependency in libraries[index].Interface.Dependencies)
            {
                if (librariesByIdentity.ContainsKey(dependency.AssemblyIdentity)) continue;
                string name = AssemblyNameReference.Parse(dependency.AssemblyIdentity).Name;
                if (discovered.Remove(name, out Source? pending)) Load(pending);
            }
        ContractDependencyGraph.Validate(libraries.Select(library => library.Interface));
        Modules(libraries);
    }

    ImportResolution(ImportResolution parent, ContractInterface contract)
    {
        identityOwner = parent.identityOwner;
        libraries = parent.libraries;
        librariesByIdentity = parent.librariesByIdentity;
        simpleNames = parent.simpleNames;
        implementationState = parent.implementationState;
        validatedMetadata = parent.validatedMetadata;
        allowedDependencies = contract.Dependencies.Select(dependency => dependency.AssemblyIdentity).ToHashSet(StringComparer.Ordinal);
        validatingAssembly = contract.AssemblyIdentity;
        ownsLibraries = false;
    }

    /// <summary>Binds calls of the methods <paramref name="contracts"/> names to their assumed contracts.</summary>
    internal void Assume(AssumedContracts contracts) => assumed = contracts;

    /// <summary>
    /// Binds a call or callvirt of an assumed method of an extracted assembly to its import slot, and reports
    /// whether it did; every other site is left to ordinary admission.
    /// </summary>
    internal bool AdmitAssumed(MethodReference reference, Instruction instruction, FeatureProfile profile)
    {
        if (assumed is null || instruction.OpCode.Code is not (Code.Call or Code.Callvirt) ||
            !PinnedAssemblies.Declares(reference.DeclaringType, reference.Module) ||
            reference.Resolve() is not { } definition || assumed.Find(definition) is not { } resolved)
            return false;
        if (instruction.Previous?.OpCode.OpCodeType == OpCodeType.Prefix || reference is GenericInstanceMethod ||
            instruction.OpCode.Code == Code.Callvirt && !reference.HasThis ||
            reference.DeclaringType is TypeSpecification || reference.ExplicitThis ||
            (reference.CallingConvention & ~MethodCallingConvention.Generic) != MethodCallingConvention.Default)
            throw new InvalidDataException("An assumed contract binds plain calls of a non-generic method: " +
                definition.FullName);
        if (reference.FullName != definition.FullName || reference.HasThis != definition.HasThis)
            throw new InvalidDataException("Mismatched assumed method reference: " + reference.FullName);
        string identity = Nethermind.LeanCIL.AssumedContracts.Identity(resolved);
        int slot = bindingSlots.GetValueOrDefault(identity, -1);
        if (slot >= 0 && bindings[slot].Local?.Token != definition.MetadataToken.ToInt32())
            throw new InvalidDataException("Ambiguous local contract binding: " + identity);
        if (slot < 0)
        {
            slot = bindings.Count;
            bindings.Add(new(slot, identity, resolved.ImplementationPath, resolved.ImplementationSha256,
                assumed.Path, assumed.Sha256, assumed.Sha256, resolved.Entry.contract, "", definition.FullName,
                definition.Parameters.Count, definition.ReturnType.MetadataType != MetadataType.Void, profile.Name,
                resolved.Kind, null, null, null, resolved.Entry.assumption,
                [new AssumedContract(resolved.AssemblyIdentity, identity, resolved.Entry.assumption)], false, [], [],
                null, [], null, [], [], ImportedLayoutMetadata.ComputedLean([], profile.Architecture),
                new LocalSlot(definition.MetadataToken.ToInt32(), definition.HasThis, false)));
            bindingSlots.Add(identity, slot);
        }
        if (instruction.OpCode.Code == Code.Callvirt && definition.IsVirtual && !definition.IsFinal &&
            !definition.DeclaringType.IsSealed && bindings[slot].Local is { Dispatched: false } local)
            bindings[slot] = bindings[slot] with { Local = local with { Dispatched = true } };
        sites[instruction] = slot;
        return true;
    }

    internal static bool External(MethodReference reference, ModuleDefinition module) =>
        reference.DeclaringType.Scope is AssemblyNameReference scope && scope.FullName != module.Assembly.Name.FullName;

    void BindEffect(MethodDefinition caller, MethodReference reference, Instruction instruction,
        ExternalEffects.Target effect)
    {
        BindCaller(reference, instruction, effect.Signature, null, effect);
        if (effect.Monitor) monitorCallers.Add(caller);
    }

    internal void Admit(MethodDefinition caller, MethodReference reference, Instruction instruction,
        FeatureProfile profile)
    {
        var scope = reference.DeclaringType.Scope;
        string assembly = scope is AssemblyNameReference external ? external.FullName : scope.Name;
        // A file beside the DLL alone does not select a contract for an explicit effect.
        bool hasSidecar = librariesByIdentity.ContainsKey(assembly) ||
            discovered.TryGetValue(scope.Name, out var source) &&
            (source.ExpectedSha256.Length > 0 || source.ExpectedInterfaceDigest.Length > 0);
        var effect = Effects?.Select(reference, instruction, hasSidecar);
        if (effect is not null && !hasSidecar)
        {
            BindEffect(caller, reference, instruction, effect);
            return;
        }
        // Shapes no sidecar can import are rejected before any sidecar is read or suggested.
        if (instruction.OpCode.Code != Code.Call)
            throw new InvalidDataException("Contract imports support call only, not callvirt, newobj or ldftn.");
        if (reference is not GenericInstanceMethod && reference.HasGenericParameters ||
            reference.DeclaringType is TypeSpecification || reference.DeclaringType.HasGenericParameters ||
            reference is GenericInstanceMethod generic && generic.GenericArguments.Count != generic.ElementMethod.GenericParameters.Count)
            throw new InvalidDataException("Contract imports require an exact closed generic instantiation on a non-generic declaring type.");
        if (reference.DeclaringType.Scope.Name is "System.Runtime" or "System.Runtime.Intrinsics" or "System.Memory" or "System.Private.CoreLib" or "mscorlib" or "netstandard")
            throw new InvalidDataException($"External managed dependency: {reference.FullName}\n  Contract imports from framework assemblies are not supported.");
        if (allowedDependencies is not null && !allowedDependencies.Contains(assembly))
            throw new InvalidDataException("Undeclared contract dependency: " + assembly + " required by " + validatingAssembly);
        if (!librariesByIdentity.ContainsKey(assembly) &&
            discovered.Remove(reference.DeclaringType.Scope.Name, out Source? pending))
        {
            Load(pending);
            ValidateGraph();
        }
        Library? library = librariesByIdentity.GetValueOrDefault(assembly);
        if (library is null)
            throw new InvalidDataException($"External managed dependency: {reference.FullName}\n  Next: supply --import {reference.DeclaringType.Scope.Name}.leancil.contracts and --import-sha256 {reference.DeclaringType.Scope.Name}=<hex> and --import-interface-sha256 {reference.DeclaringType.Scope.Name}=<hex>.");
        ContractMethodMetadata.Selection selection = ContractMethodMetadata.ResolveImported(reference, library.Module, profile.Architecture);
        string identity = selection.Identity;
        if (!library.Exports.TryGetValue(identity, out var export))
        {
            if (effect is null) throw new InvalidDataException("Contract export not present: " + identity);
            BindEffect(caller, reference, instruction, effect);
            return;
        }
        MethodDefinition definition = selection.Definition;
        if (library.Interface.FormatVersion == 2)
        {
            if (export.DefinitionSignature != definition.FullName ||
                !export.TypeArguments!.SequenceEqual(selection.ArgumentNames, StringComparer.Ordinal))
                throw new InvalidDataException("Contract import typed signature or raw layout differs from selected implementation metadata.");
        }
        else if (selection.Arguments.Length != 0)
            throw new InvalidDataException("Legacy contract imports cannot admit generic instances.");
        string visibility = definition.IsPublic ? "public" : definition.IsFamily || definition.IsFamilyOrAssembly ? "protected" : "private";
        if (!definition.IsStatic || definition.IsVirtual || visibility == "private" || export.Visibility != visibility ||
            reference.HasThis || reference.ExplicitThis || (reference.CallingConvention & ~MethodCallingConvention.Generic) != MethodCallingConvention.Default || definition.IsPInvokeImpl)
            throw new InvalidDataException("Contract export must be static, non-virtual and public or protected with matching visibility.");
        if (library.Interface.FormatVersion == 1)
        {
            MetadataValidation.Type(reference.ReturnType, reference.Module, returns: true);
            foreach (ParameterDefinition parameter in reference.Parameters) MetadataValidation.Type(parameter.ParameterType, reference.Module);
        }
        if (export.Signature != selection.Closed.FullName || export.ParameterCount != selection.Closed.Parameters.Count || export.HasThis != reference.HasThis ||
            export.ReturnsValue != (selection.Closed.ReturnType.MetadataType != MetadataType.Void))
            throw new InvalidDataException("Contract import signature counts mismatch.");
        if (FeatureProfile.Select(profile.Name) != profile)
            throw new InvalidDataException("Contract import requires an exact named built-in profile.");
        if (!export.Profiles.Contains(profile.Name, StringComparer.Ordinal))
            throw new InvalidDataException("Contract import profile not listed: " + profile.Name);
        ContractCertification certification = library.Certifications.GetValueOrDefault((identity, profile.Name))
            ?? throw new InvalidDataException("Contract import certification not present for profile: " + profile.Name);
        if (certification.ImplementationSha256 != library.Interface.ImplementationSha256 ||
            certification.InterfaceDigest != library.Interface.InterfaceDigest || certification.ClosureDigest != export.ClosureDigest)
            throw new InvalidDataException("Contract import certification binding mismatch.");
        (string Identity, string Profile) key = (identity, profile.Name);
        if (!validatedMetadata.TryGetValue(key, out ValidatedMetadata metadata))
        {
            ImportedLayoutMetadata.SelectedLayout[] selected = [];
            ContractLayout[] actualLayouts = [];
            if (library.Interface.FormatVersion == 2)
            {
                selected = ImportedLayoutMetadata.Signature(selection.Reference, library.Module, profile.Architecture);
                actualLayouts = [.. selected.Select(item => item.Layout)];
                if (!MetadataEqual(export.TypedSignature, selection.Signature) || !MetadataEqual(export.Layouts, actualLayouts))
                    throw new InvalidDataException("Contract import typed signature or raw layout differs from selected implementation metadata.");
            }
            metadata = new(actualLayouts, ImportedLayoutMetadata.ComputedLean(selected, profile.Architecture));
        }
        StaticIdentity.ValidateFields(certification.StaticIdentities, library.Module);
        if (library.Interface.IsReferenceAssembly &&
            InitializationAssumption.ForProfile(export, profile.Name).Length != 0)
            throw new InvalidDataException("Initialization assumptions require the implementation DLL metadata.");
        if (export.Assumption is not null) ValidateAssumed(library, export, definition, profile);
        else if (!library.Interface.IsReferenceAssembly)
            ValidateImplementation(library, export, certification, profile);
        MarkUsed(library);
        int slot = bindingSlots.GetValueOrDefault(identity, -1);
        if (slot < 0)
        {
            slot = bindings.Count;
            bindings.Add(new(slot, identity, Path.GetFullPath(library.Source.ImplementationPath), library.Interface.ImplementationSha256,
                Path.GetFullPath(library.Source.SidecarPath), library.SidecarSha256, library.Interface.InterfaceDigest,
                export.ContractConstant, export.ClosureDigest, export.Signature, export.ParameterCount, export.ReturnsValue, profile.Name, export.Kind,
                certification.Theorem, certification.Statement, certification.StatementDigest, export.Assumption,
                AssumedContract.Ordered((export.Assumption is { } assumed
                    ? [new AssumedContract(library.Interface.AssemblyIdentity, identity, assumed)]
                    : Array.Empty<AssumedContract>()).Concat(export.AssumedDependencies ?? [])),
                library.Interface.IsReferenceAssembly,
                certification.StaticIdentities, InitializationAssumption.ForProfile(export, profile.Name),
                export.DefinitionSignature,
                export.TypeArguments ?? [], export.TypedSignature, export.Layouts ?? [], metadata.ActualLayouts,
                metadata.ComputedLayouts, Effect: effect));
            bindingSlots.Add(identity, slot);
        }
        sites[instruction] = slot;
        validatedMetadata.TryAdd(key, metadata);
    }

    void MarkUsed(Library library)
    {
        Stack<Library> pending = new();
        pending.Push(library);
        while (pending.TryPop(out Library? selected))
        {
            if (!used.Add(selected)) continue;
            foreach (ContractDependency dependency in selected.Interface.Dependencies)
                pending.Push(librariesByIdentity[dependency.AssemblyIdentity]);
        }
    }

    void ValidateAssumed(Library library, ContractExport export, MethodDefinition definition, FeatureProfile profile)
    {
        if (library.Interface.IsReferenceAssembly)
            throw new InvalidDataException("An assumed contract import requires the implementation DLL: " + definition.FullName);
        (string Identity, string Profile) key = (export.Identity, profile.Name);
        if (implementationState.GetValueOrDefault(key) == 2) return;
        ValidateAssumedBody(library.Module, library.Interface.AssemblyIdentity, definition,
            export.DefinitionSignature ?? export.Signature, export.TypeArguments, profile);
        implementationState[key] = 2;
    }

    /// <summary>
    /// Rejects an assumed contract over <paramref name="definition"/> unless its body reaches a P/Invoke, or it is a
    /// managed method that is extractable under <paramref name="profile"/> without imports or initialization
    /// assumptions.
    /// </summary>
    /// <remarks>
    /// For a method that reaches no P/Invoke, the assumption stands in for the proof only: its body still passes the
    /// admission an extraction would, so it cannot hide unsupported code, a cross-assembly call or mutable static
    /// state. Static data it reads, such as a constant table, belongs to the implementation the caller pins by
    /// SHA-256. A body that calls a P/Invoke is not validated at all, so its assumption must cover the managed code
    /// too.
    /// </remarks>
    internal static void ValidateAssumedBody(ModuleDefinition module, string assemblyIdentity, MethodDefinition definition,
        string signature, string[]? typeArguments, FeatureProfile profile)
    {
        if (ReachesPlatformInvoke(definition)) return;
        using var independent = InterfaceAssumptions.WithoutCaller();
        try { MetadataValidation.Validate(module, assemblyIdentity, signature, profile, typeArguments: typeArguments); }
        catch (InvalidDataException error)
        {
            throw new InvalidDataException("An assumed contract requires a method whose body reaches a P/Invoke or " +
                "is admitted under its profile: " + definition.FullName + ": " + error.Message, error);
        }
    }

    /// <summary>
    /// Whether <paramref name="method"/> or a method of its own module that its body calls, transitively, is a
    /// P/Invoke, such as a <c>[DllImport]</c> declaration or the stub a <c>[LibraryImport]</c> method calls.
    /// </summary>
    internal static bool ReachesPlatformInvoke(MethodDefinition method)
    {
        HashSet<MethodDefinition> visited = [];
        Stack<MethodDefinition> pending = new([method]);
        while (pending.TryPop(out MethodDefinition? current))
        {
            if (!visited.Add(current)) continue;
            if (current.IsPInvokeImpl) return true;
            if (!current.HasBody) continue;
            foreach (Instruction instruction in current.Body.Instructions)
            {
                if (instruction.OpCode.Code is not (Code.Call or Code.Callvirt or Code.Newobj or Code.Jmp))
                    continue;
                MethodReference? callee = instruction.Operand as MethodReference;
                if ((callee as GenericInstanceMethod)?.ElementMethod is { } element) callee = element;
                if (callee is MethodDefinition target && target.Module == method.Module) pending.Push(target);
            }
        }
        return false;
    }

    void ValidateImplementation(Library library, ContractExport export, ContractCertification certification, FeatureProfile profile)
    {
        (string Identity, string Profile) key = (export.Identity, profile.Name);
        int state = implementationState.GetValueOrDefault(key);
        if (state == 2) return;
        if (state == 1) throw new InvalidDataException("Recursive contract implementation validation: " + export.Identity);
        implementationState[key] = 1;
        try
        {
            using var independent = InterfaceAssumptions.WithoutCaller();
            using ImportResolution imports = new(this, library.Interface);
            var assumptions = InitializationAssumption.ForProfile(export, profile.Name);
            var ownTypes = assumptions.Where(item => item.AssemblyIdentity == library.Interface.AssemblyIdentity)
                .Select(item => item.TypeName).ToArray();
            MethodDefinition[] implementation = MetadataValidation.Validate(library.Module, library.Interface.AssemblyIdentity,
                export.DefinitionSignature ?? export.Signature, profile, initializedTypes: ownTypes, imports: imports,
                typeArguments: export.TypeArguments, importedByref: type => imports.ValidateByref(type, profile));
            var actualAssumptions = InitializationAssumption.Normalize(ownTypes.Select(type =>
                new InitializationAssumption(library.Interface.AssemblyIdentity, type))
                .Concat(imports.InitializationAssumptions()));
            if (!assumptions.SequenceEqual(actualAssumptions))
                throw new InvalidDataException("Contract import initialization assumptions differ from its dependencies.");
            StaticIdentityRecord[] actualStatics = LeanEmitter.StaticIdentities(implementation, profile);
            StaticIdentityRecord[] certifiedStatics = certification.StaticIdentities.OrderBy(item => item.Identity, StringComparer.Ordinal).ToArray();
            if (!actualStatics.SequenceEqual(certifiedStatics))
                throw new InvalidDataException("Contract import static identities differ from the selected implementation.");
            imports.ValidateStatics(actualStatics);
            // Every assumed contract the implementation relies on must be named by its pinned export.
            AssumedContract[] declared = export.AssumedDependencies ?? [];
            if (imports.AssumedContracts().Any(assumed => !declared.Contains(assumed)))
                throw new InvalidDataException(
                    "Contract import relies on assumed contracts its export does not name: " + export.Identity);
            implementationState[key] = 2;
        }
        catch
        {
            implementationState.Remove(key);
            throw;
        }
    }

    /// <summary>The assumed contracts the bound imports rely on, directly or through their own imports.</summary>
    internal AssumedContract[] AssumedContracts() =>
        AssumedContract.Ordered(bindings.SelectMany(binding => binding.AssumedContracts));

    internal void ValidateStatics(IEnumerable<StaticIdentityRecord> application) =>
        StaticIdentity.Validate(application.Concat(bindings.SelectMany(binding => binding.StaticIdentities)));

    static bool MetadataEqual<T>(T expected, T actual) => JsonElement.DeepEquals(
        JsonSerializer.SerializeToElement(expected, ContractInterface.Json), JsonSerializer.SerializeToElement(actual, ContractInterface.Json));

    internal string? Identity(Instruction instruction) =>
        sites.TryGetValue(instruction, out int slot) ? bindings[slot].Identity :
        callerSites.TryGetValue(instruction, out int index) ? callerBindings[index].Identity : null;

    /// <summary>Whether an unlinked call names an import linked in the same body.</summary>
    internal bool NamesLinkedImport(MethodReference target, IReadOnlySet<string> linked, FeatureProfile profile)
    {
        if (GenericEvidence.UnlinkedExternalName(target) is not { } name) return false;
        if (linked.Contains(name)) return true;
        // A typed import identifies the closed MethodSpec. A dead call must never load a sidecar.
        if (target is not GenericInstanceMethod || target.DeclaringType.Scope is not AssemblyNameReference scope ||
            !librariesByIdentity.TryGetValue(scope.FullName, out var library) || library.Interface.FormatVersion != 2)
            return false;
        try
        {
            var selection = ContractMethodMetadata.ResolveImported(target, library.Module, profile.Architecture);
            return linked.Contains(selection.Identity);
        }
        catch (InvalidDataException)
        {
            // A signature outside the typed contract format cannot name a certified instantiation.
            return false;
        }
    }

    /// <summary>
    /// Binds an unprefixed `callvirt` to one slot for its contract, effect or both. Each called member of the
    /// opaque receiver must have an explicit selection.
    /// </summary>
    internal bool AdmitInterface(MethodReference reference, Instruction instruction, ModuleDefinition module)
    {
        // A constrained call resolves its receiver's own method as before.
        if (instruction.OpCode.Code != Code.Callvirt || instruction.Previous?.OpCode.OpCodeType == OpCodeType.Prefix)
            return false;
        var (selector, effectSelector) = Interfaces.Select(reference);
        if (selector is null && effectSelector is null)
            return Interfaces.Declares(reference.DeclaringType)
                ? throw new InvalidDataException("No assumed interface contract names " + reference.FullName +
                    "; select a contract or an effect for every member the method calls.")
                : false;
        if (!External(reference, module) || PinnedAssemblies.Active?.ModuleOf(reference.DeclaringType) is not null ||
            reference.DeclaringType.Scope is AssemblyNameReference scope &&
            PinnedAssemblies.Active?.IsPlatform(scope) == true)
            throw new InvalidDataException("Assumed interface contracts bind members of assemblies outside the " +
                "extraction; this member's declaring assembly is selected, pinned with --reference or a platform " +
                "assembly.");
        if (reference is GenericInstanceMethod || reference.HasGenericParameters ||
            reference.DeclaringType is TypeSpecification || reference.DeclaringType.HasGenericParameters ||
            !reference.HasThis || reference.ExplicitThis ||
            reference.CallingConvention != MethodCallingConvention.Default)
            throw new InvalidDataException("An assumed interface contract needs a nongeneric instance member of a " +
                "nongeneric interface.");
        MetadataValidation.Type(reference.ReturnType, reference.Module, returns: true);
        foreach (ParameterDefinition parameter in reference.Parameters)
            MetadataValidation.Type(parameter.ParameterType, reference.Module);
        ExternalEffects.Target? effect = null;
        if (effectSelector is not null)
        {
            effect = ExternalEffects.CheckedTarget(reference, instruction, instance: true);
            Interfaces.AdmitEffect(reference, effectSelector);
        }
        BindCaller(reference, instruction, selector ?? effectSelector!,
            selector is null ? null : Interfaces.Contracts[selector], effect);
        return true;
    }

    static string CallerIdentity(MethodReference reference) =>
        LayoutEvidence.Scope(reference.DeclaringType) + "::" + reference.FullName;

    void BindCaller(MethodReference reference, Instruction instruction, string member, string? contract,
        ExternalEffects.Target? effect)
    {
        string identity = CallerIdentity(reference);
        if (!callerSlots.TryGetValue(identity, out int index))
        {
            index = callerBindings.Count;
            callerSlots.Add(identity, index);
            callerBindings.Add(new(index, identity, member, contract, reference.Parameters.Count,
                reference.ReturnType.MetadataType != MetadataType.Void, reference.HasThis, effect));
        }
        else if (callerBindings[index].HasThis != reference.HasThis ||
            !MetadataEqual(callerBindings[index].Effect?.Metadata, effect?.Metadata))
            throw new InvalidDataException("Ambiguous external call binding: " + identity);
        callerSites[instruction] = index;
    }

    internal bool ValidateByref(TypeReference type, FeatureProfile profile)
    {
        if (type is not ByReferenceType reference || ContractMethodMetadata.Primitive(reference.ElementType) ||
            RuntimeModels.SupportedType(reference.ElementType) || ValueTuples.Is(reference.ElementType) ||
            reference.ElementType.Scope is not AssemblyNameReference scope) return false;
        // Framework layouts stay on the existing runtime-model path, which checks their exact scope and shape;
        // a pinned reference's layout is extracted from its own metadata instead.
        if (FrameworkScope(scope) || PinnedAssemblies.Active?.ModuleOf(reference.ElementType) is not null) return false;
        ContractMethodMetadata.RejectModifiers(reference);
        Library library = TypedLibrary(scope, "Imported byref layout", reference);
        PublishedClosure(reference.ElementType, library, profile, requirePublished: false);
        return true;
    }

    /// <summary>
    /// Admits a local whose value type is defined directly in a pinned typed import and whose whole
    /// layout closure that import publishes with metadata equal to the selected DLL.
    /// </summary>
    internal bool ValidateLocal(TypeReference type, FeatureProfile profile)
    {
        if (type is TypeSpecification || !type.IsValueType || ContractMethodMetadata.Primitive(type) ||
            type.Scope is not AssemblyNameReference scope || FrameworkScope(scope) ||
            PinnedAssemblies.Active?.ModuleOf(type) is not null) return false;
        ContractMethodMetadata.RejectModifiers(type);
        Library library = TypedLibrary(scope, "Imported aggregate local", type);
        TypeDefinition definition = ImportedLayoutMetadata.Definition(type, library.Module);
        if (MetadataValidation.IsByRefLike(definition))
            throw new InvalidDataException("Unsupported byref-like imported aggregate local: " + type.FullName);
        foreach (var item in PublishedClosure(definition, library, profile, requirePublished: true))
            localLayouts.TryAdd(item.Layout.Identity, item.Definition);
        return true;
    }

    /// <summary>
    /// The selected definitions of every admitted imported local layout. Each must also be carried by
    /// a bound typed call, so the kernel binds the caller's table entry to that slot's metadata.
    /// </summary>
    internal TypeDefinition[] LocalLayouts()
    {
        foreach (string identity in localLayouts.Keys)
            if (!bindings.Any(binding => binding.ActualLayouts.Any(layout => layout.Identity == identity)))
                throw new InvalidDataException(
                    "Imported aggregate local has no bound typed call that publishes its layout: " + identity);
        return [.. localLayouts.Values];
    }

    // Framework layouts stay on the existing runtime-model path, which checks their exact scope and shape.
    static bool FrameworkScope(AssemblyNameReference scope) =>
        scope.Name is "System.Runtime" or "System.Runtime.Intrinsics" or "System.Memory";

    Library TypedLibrary(AssemblyNameReference scope, string use, TypeReference type)
    {
        if (allowedDependencies is not null && !allowedDependencies.Contains(scope.FullName))
            throw new InvalidDataException("Undeclared imported layout dependency: " + scope.FullName);
        if (!librariesByIdentity.ContainsKey(scope.FullName) &&
            discovered.Remove(scope.Name, out Source? pending))
        {
            Load(pending);
            ValidateGraph();
        }
        Library? library = librariesByIdentity.GetValueOrDefault(scope.FullName);
        if (library is null || library.Interface.FormatVersion != 2)
            throw new InvalidDataException(use + " requires a pinned typed interface: " + type.FullName);
        return library;
    }

    // Every layout in the selected closure must equal each published copy; locals also need one.
    ImportedLayoutMetadata.SelectedLayout[] PublishedClosure(TypeReference element, Library library, FeatureProfile profile,
        bool requirePublished)
    {
        var actual = ImportedLayoutMetadata.ForType(element, library.Module, profile.Architecture);
        foreach (var item in actual)
        {
            var layout = item.Layout;
            ContractLayout[] published = library.Interface.Exports.SelectMany(export => export.Layouts ?? [])
                .Where(candidate => candidate.Identity == layout.Identity).ToArray();
            if (requirePublished && published.Length == 0)
                throw new InvalidDataException(
                    "Imported layout is not published by its typed interface: " + layout.Identity);
            if (published.Length == 0 || published.Any(candidate => !MetadataEqual(candidate, layout)))
                throw new InvalidDataException("Imported raw layout differs from selected implementation metadata: " + layout.Identity);
        }
        return actual;
    }

    internal static string LeanSlot(Binding binding, string identity)
    {
        var digest = IdentityText.Quote(binding.ClosureDigest);
        var metadata = $"identity := {identity}, closureDigest := {digest}";
        var arity = $"parameterCount := {binding.ParameterCount}, " +
            $"hasThis := {LeanText.Bool(binding.Local?.HasThis == true)}";
        var result = $"returnsValue := {LeanText.Bool(binding.ReturnsValue)}";
        var typed = "";
        if (binding.TypedSignature is { } signature)
        {
            var published = ImportedLayoutMetadata.RawLean(binding.PublishedLayouts);
            var actual = ImportedLayoutMetadata.RawLean(binding.ActualLayouts);
            var computed = binding.ComputedLayouts;
            var layouts = $$"""{ published := {{published}}, actual := {{actual}}, computed := {{computed}} }""";
            typed = $", signature := some ({signature.Lean}), layouts := {layouts}";
        }
        var token = binding.Local is { } local ? $", token := some {(uint)local.Token}" : "";
        return $$"""{ {{metadata}}, {{arity}}, {{result}}{{typed}}{{token}} }""";
    }

    // Caller-selected slots pin no implementation. A static effect carries its exact typed MemberRef.
    internal static string LeanCallerSlot(CallerBinding binding, string identity)
    {
        var shape = binding.Effect switch
        {
            null => "interfaceDispatch := true",
            { Interface: true } => "interfaceDispatch := true, interfaceEffect := true",
            var effect => $"signature := some ({effect.Metadata.Lean})"
        };
        return $"{{ identity := {identity}, closureDigest := \"\", parameterCount := {binding.ParameterCount}, " +
            $"hasThis := {LeanText.Bool(binding.HasThis)}, returnsValue := {LeanText.Bool(binding.ReturnsValue)}, " +
            $"{shape} }}";
    }

    internal int? Slot(Instruction instruction) => sites.TryGetValue(instruction, out var slot) ? slot :
        callerSites.TryGetValue(instruction, out var index) ? bindings.Count + index : null;

    // Bound libraries, their declared dependencies and the caller's assumed contract modules contribute modules.
    internal SortedDictionary<string, string> InterfaceModules()
    {
        SortedDictionary<string, string> modules = Modules(libraries.Where(used.Contains));
        // Callees stage the same declaring modules even when they import no methods.
        if (assumed is not null)
            foreach ((string name, string source) in assumed.Modules)
            {
                if (modules.Keys.Any(other => string.Equals(other, name, StringComparison.OrdinalIgnoreCase)))
                    throw new InvalidDataException("Conflicting contract interface module: " + name);
                modules.Add(name, source);
            }
        if (!InterfaceBindings.Any()) return modules;
        foreach ((string name, string source) in Interfaces.ReadModules())
            if (modules.Keys.Any(existing => string.Equals(existing, name, StringComparison.OrdinalIgnoreCase)) ||
                !modules.TryAdd(name, source))
                throw new InvalidDataException(
                    "Assumed interface contract module collides with a published one: " + name);
        return modules;
    }

    static SortedDictionary<string, string> Modules(IEnumerable<Library> selected)
    {
        SortedDictionary<string, string> modules = new(StringComparer.Ordinal);
        Dictionary<string, string> spellings = new(StringComparer.OrdinalIgnoreCase);
        foreach (InterfaceModule module in selected.SelectMany(library => library.Interface.InterfaceModules))
        {
            if ((modules.TryGetValue(module.Name, out string? prior) && prior != module.Source) ||
                (spellings.TryGetValue(module.Name, out var spelling) && spelling != module.Name))
                throw new InvalidDataException("Conflicting contract interface module: " + module.Name);
            modules[module.Name] = module.Source;
            spellings.TryAdd(module.Name, module.Name);
        }
        return modules;
    }

    internal InitializationAssumption[] InitializationAssumptions() =>
        InitializationAssumption.Normalize(bindings.SelectMany(binding => binding.InitializationAssumptions));

    internal string EmitImports(int methodCount)
    {
        StringBuilder lean = new("import Extracted\nimport CIL.Safety.Imports\nimport CIL.Safety.OutcomeContract\n");
        foreach (string module in InterfaceModules().Keys) lean.AppendLine("import " + module);
        // The verifier does not check an interface contract's footprint, so only an empty one is admitted, and
        // definitionally, so a contract needing a proof of emptiness fails here rather than being assumed.
        foreach (var binding in InterfaceBindings)
            lean.AppendLine($"example : \u2200 input, (_root_.{binding.ContractConstant}).footprint input = " +
                "_root_.List.nil := fun _ => rfl");
        lean.AppendLine("\nnamespace Extracted\ndef ImportsHold (linked : _root_.CIL.Program) : Prop :=");
        var premises = bindings.Select(binding =>
            $"@_root_.CIL.Safety.{(binding.ContractKind == "method" ? "MethodContract" : "OutcomeContract")}.Holds _ _ _root_.{binding.ContractConstant} linked {methodCount + binding.Slot}")
            .Concat(InterfaceBindings.Select(binding =>
                $"@_root_.CIL.Safety.MethodContract.Holds _ _ _root_.{binding.ContractConstant} linked " +
                $"{methodCount + bindings.Count + binding.Index}"))
            .ToArray();
        lean.AppendLine(premises.Length == 0 ? "  True" : "  " + string.Join(" \u2227\n  ", premises));
        lean.AppendLine("end Extracted");
        return lean.ToString();
    }

    public void Dispose()
    {
        if (!ownsLibraries) return;
        foreach (Library library in libraries)
        {
            identityOwner?.UnregisterIdentityImage(library.Module);
            library.Module.Dispose();
        }
        libraries.Clear();
        librariesByIdentity.Clear();
        simpleNames.Clear();
        bindingSlots.Clear();
        validatedMetadata.Clear();
        used.Clear();
    }
}
