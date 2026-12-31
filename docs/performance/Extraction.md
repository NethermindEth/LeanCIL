# Extraction measurements

<!-- audience: maintainers -->

`scripts/BenchmarkExtraction.cs` measures the CPU time and allocations of `leancil extract` over the
example assembly, for one build of the extractor or several in turn. Use it before and after a
change to `Extractor/` that is meant to make extraction cheaper.

Build the extractor and the example assembly, then run the benchmark:

```sh
dotnet run --file scripts/Test.cs -- --build-tools
dotnet run --file scripts/BenchmarkExtraction.cs
```

To compare builds, build each into its own directory and name them. Give the first build a second
time: the difference between its two results is the spread that a gain has to exceed.

```sh
dotnet run --file scripts/BenchmarkExtraction.cs -- --cli before/Nethermind.LeanCIL.dll \
  --cli after/Nethermind.LeanCIL.dll --cli before/Nethermind.LeanCIL.dll
```

The builds are measured in the order given and, in every second repetition, in reverse.

| Option | Default | Meaning |
| --- | --- | --- |
| `--cli` | `Extractor/bin/Nethermind.LeanCIL.dll` | An extractor build; repeat the option for several |
| `--assembly` | `Examples/Assembly/bin/Examples.dll` | The assembly to extract from |
| `--every` | 4 | Take one in this many of its methods, then keep those the first build accepts |
| `--repetitions` | 3 | Measurements of each build and workload |

## Workloads

| Workload | What is measured |
| --- | --- |
| `cold` | Ten methods, each extracted once in a new process, with loading and compiling the extractor |
| `separate` | Every selected method extracted on its own in one process, on its second pass |
| `batch` | The same methods as one extraction batch, which shares parsed assemblies, on its second pass |

Every measurement runs in a new process. The `separate` and `batch` figures leave out the first pass,
which compiles the extractor.

## Reading the output

The console and `artifacts/ExtractionBenchmark/results.csv` give CPU time, allocated bytes, gen2
collections and a SHA-256 digest of the written files. The digest covers the generated Lean and the
manifests without the hash of the extractor that wrote them. The script fails when the same methods
give different files in two builds or workloads, after it has written the results.

Allocated bytes repeat to within one percent on a loaded machine; CPU time does not. Compare CPU
time only within one run, and take it as a gain when it exceeds the spread between the two results
of the same build. Startup changes show only in `cold`.

## Reference figures

Windows x64, .NET SDK 11.0.100, an ordinary Release build and the default options, which select 339
methods. The machine was shared, so CPU time is the range of six measurements, from two runs.

| Workload | Methods | Allocated MiB | gen2 | CPU ms |
| --- | ---: | ---: | ---: | ---: |
| `cold` | 10 | 263 to 264 | 10 | 2,406 to 2,781 |
| `separate` | 339 | 8,717 to 8,723 | 337 | 5,609 to 6,344 |
| `batch` | 339 | 251 to 252 | 1 | 828 to 1,047 |
