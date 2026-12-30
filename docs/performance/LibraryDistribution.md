# Certified library distribution

<!-- audience: maintainers -->

This page describes the format in which CI passes the certified library between jobs, how to
measure packing and restoring it, and how to produce the library assets of a release. Read it
before changing `scripts/CI/CertifiedLibraryArchive.cs` or the library steps of the verification
workflow, or before packing a release. [CI operation](../CI.md#certified-library) describes which
runs may donate a library and which artifact a suite job takes.

## Format

CI uploads the complete certified library as one `certified-library.tar.zst` file with artifact
compression disabled. The packer uses the SDK's `ZstandardStream` at level 4 to write one frame
with a checksum. The PAX tar contains every regular file, including the hidden `.lake` tree. Each hard
link has independent file contents. Unix permission bits are stored and restored.

The producer prints the archive SHA256 in its job log, where
[donor selection](../CI.md#donors) reads it with the manifest digest.

1. Restore checks the archive digest before decompression.
2. Extraction rejects traversal paths, links, special entries and duplicate paths.
3. After `TarReader` recognises the end marker, the reader requires a full zero block. It
   accepts whole zero blocks of record padding and rejects bytes after the compressed frame.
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

One Windows x64 run with .NET 11 packed 4,063 files totalling 1,559,092,169 bytes from a
Linux CI library into 393,669,816 bytes.

| Operation | Elapsed | Peak working set |
| --- | ---: | ---: |
| Pack | 9.104 s | 47.6 MiB |
| Restore | 4.865 s | 54.1 MiB |

Compare the SHA256 of every restored file with its source and check permissions on Unix.

## Regression tests

```sh
dotnet run --file scripts/TestLibraryArchive.cs -c Release
```

The tests cover complete payloads, hidden files, executable permissions, hard-link contents,
source symlink rejection, an archive inside the library or reached through a link into it,
missing and wrong digests, truncated frames, extra data, malformed tar endings, raw-directory
artifacts, traversal, tar links and devices, and duplicate entries. Each unsafe tar has a valid
manifest and must fail for its specific entry. The Linux tests use the cache's hard-link helper
and reject source symlinks. The archive through a link tries a junction first on Windows and
reports a skipped junction before trying a directory symlink if that fails. It prints SKIP
where the filesystem cannot create either link.
