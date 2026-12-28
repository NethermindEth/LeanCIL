# Lean toolchain distribution

<!-- audience: maintainers -->

The preparation job uses `scripts/Toolchain.cs` to pass one Linux x64 installation to every
verification worker. The release workflow installs the toolchain separately on each target OS.
It publishes certified library ZIPs, which use a [different format](LibraryDistribution.md).

## Format

The producer archives elan's launchers and settings and the full installation selected by
`lean --print-prefix`. The prefix must be a direct child of the job's elan toolchain directory
and contain an executable `bin/leanchecker`. The runner does not need a separate compressor
or archive utility.

`scripts/CI/ToolchainArchive.cs` streams a PAX tar into one Zstandard frame at level 4 with
a checksum. The upload action disables additional ZIP compression. The tar retains executable
permissions and relative symbolic links. On Linux, the packer uses the device and inode from
the OS's `statx` API to preserve hard links between launchers.

The producer records SHA256 digests for both the compressed bytes and the checkout's
`lean-toolchain`. Each worker compares both before extraction, uses a fresh staging directory,
and checks the end of the compressed stream. The worker publishes the restored installation
to later steps only after both Lean and Lake report their versions. The worker downloads no
separate release.

## Measuring

Run this command at the repository root with an installed elan home and the selected toolchain's
directory. Use absolute paths and quote each path containing spaces.

```sh
dotnet run --file scripts/Toolchain.cs -c Release -- measure <elan-home> <installed-prefix>
```

The command needs room for the compressed file and a fresh installation in the system temporary
directory. It packs and restores the supplied files without launching them. It prints archive
bytes, elapsed time for each operation and the peak working set of the measuring process.
The figures include hashing and exclude compilation and network transfer.

These individual runs used the Linux x64 Lean 4.35.0 installation and .NET SDK 11.0.100 on
a busy development machine. The Linux run used the WSL Ubuntu filesystem.

| Measurement host | Archive bytes | Pack | Restore | Peak working set |
| --- | ---: | ---: | ---: | ---: |
| Linux x64 | 768,760,453 | 16.92 s | 12.61 s | 71.0 MiB |
| Windows x64 | 768,753,061 | 11.49 s | 14.59 s | 58.8 MiB |

The Windows measurement writes each launcher as a separate file. Use a Linux host to measure
the production hard links and file modes.
