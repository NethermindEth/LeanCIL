# Certified library distribution

<!-- audience: maintainers -->

This page describes the format in which CI passes the certified library between jobs, how to
measure packing and restoring it, and how to produce the library assets of a release. Read it
before changing `scripts/CI/CertifiedLibraryArchive.cs` or the library steps of the verification
workflow, or before packing a release. [CI operation](../CI.md#certified-library) describes which
runs may donate a library and which artifact a suite job takes.

## Format

CI uploads the complete certified library as one `certified-library.tar.zst` file with artifact
compression disabled. The PAX tar contains every regular file, including the hidden `.lake` tree. Each
hard link has independent file contents. Unix permission bits are stored and restored.

`scripts/CI/ParallelZstandardStream.cs` cuts the tar into 16 MiB pieces and uses the SDK's
`ZstandardEncoder` at level 3 to compress each piece into a frame with its own checksum. It compresses
one frame per processor at a time, up to eight. Any Zstandard decoder reads the consecutive frames as
one stream.

The producer prints the archive SHA256 in its job log, where
[donor selection](../CI.md#donors) reads it with the manifest digest.

1. Restore checks the archive digest before decompression.
2. Extraction rejects traversal paths, links, special entries and duplicate paths.
3. After `TarReader` recognises the end marker, the reader requires a full zero block. It
   accepts whole zero blocks of record padding and rejects any other data after them. An archive
   without its last frame has no complete end marker and is rejected.
4. Restore checks the manifest digest before publishing the directory.

The library's source, toolchain and file-hash checks run afterward, followed by kernel replay
unless the producer ran reviewed producer code.

A raw-directory artifact is accepted only when its producer logged no archive digest; it is
checked against the manifest digest alone. An archive without its trusted digest is rejected. A
failed donor restore permits fresh preparation; a failed suite restore fails the suite.

No separate compressor is required. Producers using this format can supply the same archive
and digest inputs to the consumer workflow. The [Lean toolchain archive](ToolchainDistribution.md)
has its own installer and preserves links.

## Release assets

A release package of the tool can carry a descriptor of a certified library for each supported
runtime, which the tool [downloads on a cache miss](../CLI.md#library-cache). For each runtime,
from the exact sources that will be packaged, prepare and replay a library, then create its
archive and package descriptor. Take `PRODUCER_SHA256` from the preparation command's output, so
that the digest is independent of the directory being archived:

```sh
dotnet run --file scripts/PrepareLibrary.cs -- artifacts/release-library
dotnet run --file scripts/PackageCertifiedLibrary.cs -- artifacts/release-library PRODUCER_SHA256 vVERSION artifacts/release-assets
```

The four-argument command produces a schema 1 descriptor for a local build. It checks the
entire producer artifact, replays its modules and validates the bytes written to the archive.
The [release workflow](../CI.md#maintenance-and-releases) uses `--workflow` and requires
schema 2 descriptors bound to its checkout and run. For a local tool package, collect the
generated `certified-library-release.*.json` files of the supported runtimes into one directory
and pass that directory when packing the CLI.

```sh
dotnet pack Extractor -c Release -p:CertifiedLibraryReleaseDirectory=/absolute/path/to/release-assets
```

A locally packed tool downloads ZIP files only from the named release in `NethermindEth/LeanCIL`.
If that release lacks the exact archive in the descriptor, the tool builds the library from its
packaged sources. The consumer trusts the descriptor through the installed tool or a pin via
`LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR` (file or directory), so neither a mutable release asset
nor a manifest inside its ZIP can authorize replacement bytes. On `main`,
`.github/workflows/release-library.yml` computes the platform-independent library source key
(`dotnet run --file scripts/PackageCertifiedLibrary.cs -- --release-tag`). It skips rebuilding
when the [release inventory](../CI.md#maintenance-and-releases) for
`certified-library-<source-key-prefix>` lists the planned tool package and all three platforms'
archives and descriptors as uploaded. Otherwise the workflow certifies `linux-x64`, `win-x64`
and `osx-arm64` in parallel and publishes their archives, descriptors and a single cross-platform
`.nupkg` tool package under that prerelease tag. The local commands above produce files on disk.
A tool with no descriptor builds the library locally.

## Check first use of a published package

Run this check locally from a compatible LeanCIL checkout. Choose a public
[`NethermindEth/LeanCIL` release](https://github.com/NethermindEth/LeanCIL/releases) with a
`vMAJOR.MINOR.PATCH` tag (optionally with a prerelease suffix such as `-rc.1`) or a
`certified-library-` tag followed by 12 lowercase hex digits.
Obtain the tool package's 64-character lowercase SHA-256 from a trusted source independent
of the download. Install the pinned .NET SDK and the release's Lean toolchain before timing.

```sh
dotnet run --file scripts/CheckPublishedRelease.cs -- RELEASE_TAG TRUSTED_PACKAGE_SHA256
```

Before installation, the command checks the downloaded `.nupkg` against that digest, the
requested package ID and version, the checkout's `lean-toolchain` and the release descriptor
for the current runtime. For schema 2 it also checks the producer workflow, repository commit
and packaged toolchain against the descriptor. It installs the tool from a private feed and
builds the example assembly. The installed tool runs `extract` and `verify` for `Arithmetic.Add` in a
temporary directory with an empty LeanCIL cache. The check requires a certificate
for `ExampleProof.correctness` bound to the example assembly, extraction and proof, a downloaded
library matching the packaged key and manifest digest, and a successful kernel replay trace.
A source build or a cache hit fails the check. The command refuses to run when `CI` or
`GITHUB_ACTIONS` is `true`, since the verifier builds from source there.

Save stdout for the JSON report. Child process output goes to stderr. The report identifies
the runtime, toolchain, package and archive sizes, and elapsed seconds for each command.
`packageDownloadSeconds` measures the tool package transfer. `verifySeconds` includes
`libraryOpenSeconds`, which combines the library download, authentication, unpacking, kernel
replay and installation. `libraryReplaySeconds` measures successful replay commands within
that interval. The verifier does not time the library transfer separately. `totalSeconds`
runs from the package request through the end of verification. Any toolchain acquisition by
elan also counts toward that total. The command removes its temporary installation, NuGet
packages, library cache, traces and example outputs on exit.

## Windows first use

The [release](https://github.com/NethermindEth/LeanCIL/releases/tag/certified-library-ce98f3e9eefd)
contains `Nethermind.LeanCIL` version `0.1.0-main.ce98f3e9eefd` (3,835,327 bytes).
The [producer run](https://github.com/NethermindEth/LeanCIL/actions/runs/53229496887)
built it from `f86be60554c5211590d313a6038532ac3f989294`. Its schema 1 descriptors pin the
library and digests. The schema 2 workflow checks are outside these measurements.

Each row times one redirected `verify` command from the PowerShell session below. The shared
Windows x64 machine had a 16-core Ryzen 9 9950X, 256 GiB of RAM, .NET SDK 11.0.100 and
Lean 4.37.1. Lean used two threads. These single samples depend on machine load. Times exclude
installation, compilation of the example and extraction. The separate `CheckPublishedRelease.cs`
command includes those steps in its total.

| Add verification | Elapsed | Certificate `libraryBuild` | Library work |
| --- | ---: | --- | --- |
| Empty cache | 90.31 s | `release` | 85.08 s to open, including 16.29 s to replay 500 modules |
| Unchanged rerun | 3.04 s | `cache` | 0.48 s to open |
| `--fresh` | 5.44 s | `cache` | 0.25 s to open, then proof and support checked again |
| `--rebuild-library` | 531.66 s | `fresh` | 505.78 s to build from source and 16.77 s to replay |

The Windows ZIP matched the GitHub digest and the packaged descriptor. The installed manifest
matched the descriptor. Of the 85.08 s spent opening the library, 16.29 s went to replay.
The remaining 68.79 s includes the download, authentication, unpacking and installation.
The trace does not time authentication separately.

Install .NET SDK 11.0.100, elan and GitHub CLI first. Start PowerShell 7.4 or later in a clean
checkout of the producer commit. Use a local session with no CI flags or LeanCIL overrides.
Prepare the Lean toolchain, private tool installation and extracted example before timing.

```powershell
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$work = (New-Item -ItemType Directory -Path .work/first-use).FullName
$env:DOTNET_CLI_HOME = "$work/cli"
$env:NUGET_PACKAGES = "$work/packages"
$env:LEANCIL_CACHE_DIR = "$work/cache"
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.37.1'
$env:LEAN_NUM_THREADS = '2'
elan toolchain install $env:ELAN_TOOLCHAIN
$version = '0.1.0-main.ce98f3e9eefd'
$package = "Nethermind.LeanCIL.$version.nupkg"
$sha256 = '90abec075dbd3aeb9cf30cd523952367902764b0061162102d2e13796abbe54d'
gh release download certified-library-ce98f3e9eefd --repo NethermindEth/LeanCIL `
    --pattern $package --dir "$work/feed"
if ((Get-FileHash "$work/feed/$package").Hash -ne $sha256) { throw 'Package digest mismatch' }
'<configuration><packageSources><clear/></packageSources></configuration>' |
    Set-Content "$work/nuget.config"
dotnet tool install Nethermind.LeanCIL --version $version --tool-path "$work/tool" `
    --configfile "$work/nuget.config" --add-source "$work/feed"
$tool = "$work/tool/leancil.exe"
dotnet build Examples/Assembly -c Release
& $tool extract Examples/Assembly/bin/Examples.dll 'Arithmetic::Add(ulong,ulong)' "$work/Add"
```

To include the ZIP write interval, start the observer below in a second window now.
Run these four commands in the setup session. The first two use the default text report.
The last two request JSON to check machine-readable output during a fresh proof and a rebuild.

```powershell
function Measure-AddVerification([string]$name, [string[]]$options = @()) {
    $env:LEANCIL_TRACE_DIRECTORY = "$work/trace-$name"
    $clock = [Diagnostics.Stopwatch]::StartNew()
    & $tool verify "$work/Add" --proof Examples/Proofs/Add.lean @options `
        > "$work/$name.out" 2> "$work/$name.err"
    $clock.Stop()
    Copy-Item "$work/Add/verified.json" "$work/$name.json"
    $report = Get-Content "$work/$name.json" -Raw | ConvertFrom-Json
    "$name $($clock.Elapsed.TotalSeconds) $($report.theorem) $($report.libraryBuild)"
}
Measure-AddVerification cold
Measure-AddVerification warm
Measure-AddVerification fresh @('--fresh', '--format', 'json')
Measure-AddVerification rebuild @('--rebuild-library', '--format', 'json')
```

Use the `Opening certified Lean verification library`, `Joint kernel replay of reused Lean
verification library` and `Building fresh Lean verification library` stages to check the
breakdown. All four certificates agreed except for `libraryBuild`.

```powershell
Get-ChildItem "$work/trace-*" -Directory | ForEach-Object {
    $run = $_.Name
    Get-Content "$($_.FullName)/*.jsonl" | ForEach-Object { $_ | ConvertFrom-Json } |
        Select-Object @{ Name = 'run'; Expression = { $run } }, stage, durationSeconds, exitCode
}
foreach ($name in 'cold', 'warm', 'fresh', 'rebuild') {
    $report = Get-Content "$work/$name.json" -Raw | ConvertFrom-Json
    $report.PSObject.Properties.Remove('libraryBuild')
    $report | ConvertTo-Json -Depth 100 -Compress
}
```

The 333,550,599-byte ZIP took 62.94 s from creation to last write, excluding request setup.
For that interval, start this observer at the checkout root in a second PowerShell window
just before the cold run. Windows records the final write time when the tool closes the ZIP.

```powershell
$limit = [DateTime]::UtcNow.AddMinutes(4)
$last = $null
while ([DateTime]::UtcNow -lt $limit) {
    $zip = Get-ChildItem .work/first-use/cache -Filter '*.download-*.zip' -ErrorAction Ignore
    if ($zip) { $last = ($zip.LastWriteTimeUtc - $zip.CreationTimeUtc).TotalSeconds }
    elseif ($null -ne $last) { break }
    Start-Sleep -Milliseconds 100
}
$last
```

To check automatic fallback, point `LEANCIL_CACHE_DIR` at a new directory for each probe.
Set `LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR` to a missing file or the package's
`certified-library-release.linux-x64.json` under `$work/tool/.store`. Run the same
`verify` command with stderr visible. To reproduce the probes, press Ctrl+C when the tool
announces that it is building the 286 modules that Add imports. Left running, the tool checks
the proof against that subset, then completes the full cache after a verified result.
An explicit `--rebuild-library` builds the full library before checking the proof.

## Measuring

Use the pinned SDK to pack a prepared library and restore it to a new directory.

```sh
dotnet run --file scripts/LibraryArchive.cs -c Release -- pack <library> <new archive> <manifest-sha256>
dotnet run --file scripts/LibraryArchive.cs -c Release -- restore <directory holding the archive> \
  <new destination> <manifest-sha256> <archive-sha256>
```

`<manifest-sha256>` is the SHA256 of the library's `cache-manifest.json`. `pack` prints the
archive digest that `restore` takes. Name the archive `certified-library.tar.zst` and keep it
outside the library. Restore reports authentication, extraction and publication time separately.

For a process measurement, compile once with
`dotnet build scripts/LibraryArchive.cs -c Release -o artifacts/archive-driver`.
Replace `dotnet run --file scripts/LibraryArchive.cs -c Release --` above with
`dotnet artifacts/archive-driver/LibraryArchive.dll`. Time each process and record its peak
working set. This includes startup and hashing and excludes compilation and network transfer.

Packing time and memory depend on the number of processors. To measure with four, as on a hosted
runner, start the process with `taskset -c 0-3` on Linux or `start /affinity F` in a Windows
command prompt.

On a busy Windows x64 development machine with .NET 11 and four logical processors, a library of
4,476 files totalling 1,181,882,232 bytes packed into 295,882,420 bytes. The table gives medians of
five packing and five restoring processes.

| Operation | Elapsed | Peak working set |
| --- | ---: | ---: |
| Pack | 2.0 s | 131.8 MiB |
| Restore | 4.2 s | 55.7 MiB |

Compare the SHA256 of every restored file with its source and check permissions on Unix.

## Regression tests

```sh
dotnet run --file scripts/TestLibraryArchive.cs -c Release
```

The tests cover complete payloads, hidden files, executable permissions, hard-link contents,
source symlink rejection, an archive inside the library or reached through a link into it,
missing and wrong digests, missing, truncated and corrupted frames, extra data, malformed tar
endings, raw-directory artifacts, traversal, tar links and devices, and duplicate entries. Each
unsafe tar has a valid manifest and must fail for its specific entry. The Linux tests use the cache's hard-link helper
and reject source symlinks. The archive through a link tries a junction first on Windows and
reports a skipped junction before trying a directory symlink if that fails. It prints SKIP
where the filesystem cannot create either link.
