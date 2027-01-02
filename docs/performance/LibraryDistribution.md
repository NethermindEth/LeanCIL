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

### Check cache reuse and fallback

Append `--check-fallbacks` to keep the private installation for five more checks. The
report adds a `followUps` array with `check`, `libraryBuild` and `verifySeconds` for
each of the five checks. The first-use times exclude these checks. Allow time and disk space for
four source builds and network access to the release.

| Check | Input | Expected `libraryBuild` | Required result |
| --- | --- | --- | --- |
| `fresh` | `--fresh` on the populated cache | `cache` | Reuse the library and check the proof again |
| `rebuild` | `--rebuild-library` on that cache | `fresh` | Build and replay the full library before checking the proof, with no download |
| `missing` | Local pin for a missing tag | `closure` or `fresh` | HTTP 404 and a source build |
| `incompatible` | Pin for another runtime | `closure` or `fresh` | Reject the pin before making a request and build from source |
| `digest` | Published ZIP with a changed expected SHA-256 | `closure` or `fresh` | Reject the archive and build from source |

Each of the three pin checks starts with an empty cache and supplies a temporary descriptor
through `LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR`. The package and published assets stay intact.
The `missing` check uses a local schema 1 descriptor so it can request a nonexistent tag
without claiming the producer published it. On Linux x64, `incompatible` sets the runtime
and archive name to Windows x64. On Windows x64 and macOS Arm64, it sets both to Linux x64.
The `digest` check changes one hexadecimal character of the expected digest. A timeout
cannot stand in for a missing release or a digest mismatch.
If the network fails, restore access and repeat the check.

In these three cases, `closure` means the verifier checked the proof against just the
framework modules it imports, and `fresh` means it built the full library before checking
the proof. The elapsed time includes completing the full library after a `closure` result.
The script then runs `--fresh` against each resulting cache with the override removed.
These runs must check the proof and reuse the full library without downloading it. They
have no separate entries in `followUps`. The verifier must replay every source build.

## Windows first use

The [published tool](https://github.com/NethermindEth/LeanCIL/releases/tag/certified-library-decb2026b200)
is `Nethermind.LeanCIL` version `0.1.0-main.decb2026b200` (3,849,208 bytes).
[Run 53293506170](https://github.com/NethermindEth/LeanCIL/actions/runs/53293506170)
built it from `603c2ef48a306889baae6b6e47b67570ec8c8489`. The schema 2 descriptors in
the package match the published descriptors for Windows x64, Linux x64 and macOS Arm64.
Each identifies the source revision, workflow run, toolchain and runtime, and pins one
archive and manifest. Independent builds of the same sources can produce
[different compiled bytes](../CONSUMERS.md#compiled-library-identity).

These single samples used a shared Windows x64 machine with a Ryzen 9 9950X, 256 GiB RAM,
.NET SDK 11.0.100, Lean 4.37.1, four Lean threads and `DOTNET_PROCESSOR_COUNT=4`.
Network and CPU load varied.
Each row times one `verify --format json` command after installation, example compilation
and extraction.

| Add verification | Elapsed | Certificate `libraryBuild` | Library work |
| --- | ---: | --- | --- |
| Empty cache | 88.73 s | `release` | 81.46 s to open, including 24.22 s to replay 500 modules |
| Unchanged rerun | 4.99 s | `cache` | 0.48 s to open |
| `--fresh` | 10.38 s | `cache` | 0.48 s to open, then the verifier checked the proof again |

All three certificates agreed except for `libraryBuild`. During cold verification, the
terminal showed the start and end of library replay and progress every 10 s. Redirecting
stderr sets a 20 s interval. The fresh check finished each stage within that interval
and wrote no progress messages. Each stdout stream contained one JSON result.

The trace stages are `Opening certified Lean verification library` and
`Joint kernel replay of reused Lean verification library`. The opening time includes replay.

Install the SDK, elan, PowerShell 7.4 or later and GitHub CLI. Sign in with
`gh auth login` if needed. For both measurements use a clean checkout containing this
page and the `--check-fallbacks` option in `scripts/CheckPublishedRelease.cs`. Run each
command from its root without CI flags or LeanCIL overrides. The release tag and digest
select the tool built at `603c2ef4`. The digest comes from the matching tool in the
producer's `certified-library-release-bundle` artifact.

```powershell
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$work = (New-Item -ItemType Directory -Path .work/first-use).FullName
$env:DOTNET_CLI_HOME = "$work/cli"
$env:NUGET_PACKAGES = "$work/packages"
$env:LEANCIL_CACHE_DIR = "$work/cache"
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.37.1'
$env:LEAN_NUM_THREADS = '4'
$env:DOTNET_PROCESSOR_COUNT = '4'
elan toolchain install $env:ELAN_TOOLCHAIN
$tag = 'certified-library-decb2026b200'
$version = '0.1.0-main.decb2026b200'
$package = "Nethermind.LeanCIL.$version.nupkg"
$sha256 = '65ad0326e38eb8850ce19a8ee1fbc8c8fada82504bbd6ee5d4e87ebf59e3a095'
gh release download $tag --repo NethermindEth/LeanCIL --pattern $package --dir "$work/feed"
if ((Get-FileHash "$work/feed/$package").Hash -ne $sha256) { throw 'Package digest mismatch' }
'<configuration><packageSources><clear/></packageSources></configuration>' |
    Set-Content "$work/nuget.config"
dotnet tool install Nethermind.LeanCIL --version $version --tool-path "$work/tool" `
    --configfile "$work/nuget.config" --add-source "$work/feed"
$tool = "$work/tool/leancil.exe"
dotnet build Examples/Assembly -c Release --disable-build-servers --artifacts-path "$work/build" `
    --output "$work/example" "-p:RestoreConfigFile=$work/nuget.config"
Copy-Item -LiteralPath Examples/Proofs/Add.lean -Destination "$work/Add.lean"
& $tool extract "$work/example/Examples.dll" 'Arithmetic::Add(ulong,ulong)' "$work/Add"
foreach ($run in 'cold', 'warm', 'fresh') {
    $env:LEANCIL_TRACE_DIRECTORY = "$work/trace-$run"
    $certificate = "$work/Add/verified.json"
    if (Test-Path -LiteralPath $certificate) { Remove-Item -LiteralPath $certificate }
    $clock = [Diagnostics.Stopwatch]::StartNew()
    if ($run -eq 'fresh') {
        & $tool verify "$work/Add" --proof "$work/Add.lean" --format json --fresh `
            > "$work/$run.out" 2> "$work/$run.err"
    } else {
        & $tool verify "$work/Add" --proof "$work/Add.lean" --format json > "$work/$run.out"
    }
    $clock.Stop()
    if ($LASTEXITCODE -ne 0) { throw "verify $run failed with $LASTEXITCODE" }
    Copy-Item -LiteralPath $certificate -Destination "$work/$run.json"
    $report = Get-Content "$work/$run.json" -Raw | ConvertFrom-Json
    $result = Get-Content "$work/$run.out" -Raw | ConvertFrom-Json -NoEnumerate
    $expected = if ($run -eq 'cold') { 'release' } else { 'cache' }
    if ($result -is [array] -or $result.result -cne 'verified' -or
        $result.theorem -cne 'ExampleProof.correctness' -or $report.theorem -cne $result.theorem -or
        $report.libraryBuild -cne $expected) { throw "Unexpected result for $run" }
    "$run $($clock.Elapsed.TotalSeconds) $($report.theorem) $($report.libraryBuild)"
    $report.PSObject.Properties.Remove('libraryBuild')
    $comparable = $report | ConvertTo-Json -Compress -Depth 100
    if ($run -eq 'cold') { $first = $comparable }
    elseif ($first -cne $comparable) { throw "Certificate mismatch for $run" }
    Get-Content "$work/trace-$run/*.jsonl" | ForEach-Object { $_ | ConvertFrom-Json } |
        Select-Object stage, durationSeconds, exitCode
}
```

### Library transfer, validation and source build

A separate `CheckPublishedRelease.cs --check-fallbacks` run on the same machine opened
the Windows library in 111.58 s, including 11.47 s to replay the 500 modules. The
334,295,043-byte ZIP took 94.39 s from creation to last write, excluding request setup.
Another 0.22 s elapsed before the tool created the
staging directory. That interval includes checking the archive length and SHA-256 and
reading the ZIP directory. It excludes the checks of the extracted files and manifest.
The installed manifest matched the package pin. The `--rebuild-library` check spent
434.46 s building the library from packaged source and 21.17 s replaying it.

Open two new PowerShell sessions at the root of that same checkout, with the SDK and Lean
toolchain above. Start the ZIP observer below in the second session before running this
command in the first. Both sessions should initially use the same short system temp path.
The first session creates a private subdirectory for `TEMP` and `TMP`. You can remove it
after closing that session.

```powershell
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$scratch = [IO.Directory]::CreateTempSubdirectory('rt-').FullName
Write-Host "Temporary directory $scratch"
$env:TEMP = $env:TMP = $scratch
$env:LEAN_NUM_THREADS = '4'
$env:DOTNET_PROCESSOR_COUNT = '4'
$tag = 'certified-library-decb2026b200'
$sha256 = '65ad0326e38eb8850ce19a8ee1fbc8c8fada82504bbd6ee5d4e87ebf59e3a095'
dotnet run --file scripts/CheckPublishedRelease.cs -c Release -- $tag $sha256 --check-fallbacks
```

The observer measures the initial ZIP write. Windows records the final write time
when the tool closes the ZIP. The verifier creates the staging directory after checking
the archive. The observer reports nothing if it misses that interval.

```powershell
$pattern = Join-Path ([IO.Path]::GetTempPath()) 'rt-*/lc-*/cache/*.download-*.zip'
$start = [DateTime]::UtcNow
$limit = $start.AddMinutes(10)
$root = $null
while ([DateTime]::UtcNow -lt $limit) {
    $zip = Get-ChildItem $pattern -ErrorAction Ignore |
        Where-Object { $_.CreationTimeUtc -ge $start } | Select-Object -First 1
    if ($zip -and $zip.Length -eq 334295043) {
        $staging = Get-Item -LiteralPath ($zip.FullName -replace '\.zip$', '') -ErrorAction Ignore
        if ($staging) {
            $root = $zip.Directory.Parent.FullName
            ($zip.LastWriteTimeUtc - $zip.CreationTimeUtc).TotalSeconds
            ($staging.CreationTimeUtc - $zip.LastWriteTimeUtc).TotalSeconds
            break
        }
    }
    Start-Sleep -Milliseconds 75
}
```

Read `libraryOpenSeconds` and `libraryReplaySeconds` from the JSON report for the initial
open and replay. For the two source rebuild stages, run this in the observer window as
soon as it prints the ZIP times. The next check creates `trace-missing` when the rebuild
is complete. The script removes the temporary traces when it exits.

```powershell
if (!$root) { throw 'Repeat the check with the ZIP observer running' }
$limit = [DateTime]::UtcNow.AddMinutes(45)
while (!(Test-Path -LiteralPath "$root/trace-missing")) {
    if (!(Test-Path -LiteralPath $root)) { throw 'Check exited before the rebuild finished' }
    if ([DateTime]::UtcNow -ge $limit) { throw 'Timed out waiting for the rebuild' }
    Start-Sleep -Seconds 2
}
Get-Content "$root/trace-rebuild/*.jsonl" | ForEach-Object { $_ | ConvertFrom-Json } |
    Where-Object { $_.stage -like '*fresh Lean verification library' -and $_.exitCode -eq 0 } |
    Select-Object stage, durationSeconds
```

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
