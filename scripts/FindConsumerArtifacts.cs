#!/usr/bin/env dotnet
#:property PublishAot=false
#:include CI/ConsumerArtifacts.cs
#:include CI/CertifiedLibraryDonor.cs
#:include CI/ActionsApi.cs

using System.Text.RegularExpressions;

static string Input(string name) => Environment.GetEnvironmentVariable(name) ?? "";
var repository = Input("GITHUB_REPOSITORY");
if (!ActionsApi.RepositoryName.IsMatch(repository))
    throw new InvalidDataException("Invalid caller repository.");
var current = long.Parse(Input("GITHUB_RUN_ID"));
var revision = Input("LEANCIL_REVISION");
if (!VerifierCommit.IsMatch(revision)) throw new InvalidDataException("Missing verifier commit.");
var key = ConsumerArtifacts.Key(revision, File.ReadAllText("lean-toolchain"));
using var client = ActionsApi.CreateClient();
var actions = new ActionsApi(repository, Input("GH_TOKEN"), client);
var lookup = new ConsumerArtifacts(repository, actions.Read);
var supplied = Input("LIBRARY_ID").Length > 0;
var producer = supplied ? long.Parse(Input("LIBRARY_RUN")) : current;
var reuse = bool.Parse(Input("REUSE"));
var fresh = bool.Parse(Input("FRESH"));
var output = Input("GITHUB_OUTPUT");
File.AppendAllText(output, $"key={key}\n");

// A failed lookup must not pair an incomplete list of artifacts with trusted digests.
T? Optional<T>(Func<T?> find) where T : class =>
    CertifiedLibraryDonor.Available<T?>("Consumer artifacts", () => [find()], Console.WriteLine).SingleOrDefault();
var sources = Optional(() => lookup.Find(current, key, reuse && !supplied, reuse && !fresh));
var library = sources?.Library;
if (producer != current)
    library = Optional(() => lookup.Check(new(producer, long.Parse(Input("LIBRARY_ID")),
        Input("MANIFEST"), Input("ARCHIVE"))));
if (library is not null)
{
    Console.WriteLine($"Library candidate from run {library.Run}, artifact {library.Id}.");
    File.AppendAllText(output, $"library-run={library.Run}\nlibrary-id={library.Id}\n" +
        $"manifest-sha256={library.Manifest}\narchive-sha256={library.Archive}\n");
}
else if (producer != current)
    Console.WriteLine("The supplied library is unavailable or its producer is ineligible. Using source if needed.");
else if (!supplied) Console.WriteLine("No matching library from main. Using source if needed.");
if (sources?.Support is { } support)
{
    Console.WriteLine($"Support candidates from run {support.Run}, {support.Ids.Length} distinct manifests.");
    File.AppendAllText(output, $"support-run={support.Run}\nsupport-ids={string.Join(',', support.Ids)}\n" +
        $"support-sha256={string.Join(',', support.Digests)}\n");
}
else if (reuse && !fresh) Console.WriteLine("No matching support from main.");

partial class Program
{
    [GeneratedRegex(@"\A[0-9a-f]{40}\z")]
    private static partial Regex VerifierCommit { get; }
}
