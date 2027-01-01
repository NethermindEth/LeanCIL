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

The packaging command checks the entire producer artifact, replays its modules and validates the
bytes written to the archive. Collect the generated `certified-library-release.*.json` files of
the supported runtimes into one directory and pass that directory when packing the CLI:

```sh
dotnet pack Extractor -c Release -p:CertifiedLibraryReleaseDirectory=/absolute/path/to/release-assets
```

Publish the generated ZIP files as assets of the named release in `NethermindEth/LeanCIL` and
distribute the CLI package through the normal trusted package channel. The descriptor is either
part of the installed package or pinned explicitly by the consumer via
`LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR` (file or directory), so neither a mutable release asset
nor a manifest inside its ZIP can authorize replacement bytes. On `main`,
`.github/workflows/release-library.yml` computes the platform-independent library source key
(`dotnet run --file scripts/PackageCertifiedLibrary.cs -- --release-tag`). It skips rebuilding
when the [release inventory](../CI.md#maintenance-and-releases) for
`certified-library-<source-key-prefix>` lists the planned tool package and all three platforms'
archives and descriptors as uploaded. Otherwise the workflow certifies `linux-x64`, `win-x64`
and `osx-arm64` in parallel and publishes their archives,
descriptors and a single cross-platform `.nupkg` tool package under that prerelease tag. These
commands prepare files and neither publish a release nor upload a package. A build without
descriptors builds the library locally.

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
for the current runtime. It installs the package from a private local feed and builds the
example assembly. The installed tool runs `extract` and `verify` for `Arithmetic.Add` in a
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
