using System.Net;
using System.Text.Json;

/// <summary>Exercise the two privileged programs with an in-memory client and no checkout or job token.</summary>
internal static class MaintenanceTests
{
    static readonly DateTimeOffset Cutoff = new(2026, 1, 1, 0, 0, 0, TimeSpan.Zero);
    static readonly string Head = new('a', 40);
    const string Repository = "https://example.invalid/owner/repo";
    const string Root = "/repos/owner/repo/";
    static int checks;

    static void Require(bool condition, string message)
    {
        if (!condition) throw new InvalidDataException(message);
        checks++;
    }

    sealed class Responses(Func<HttpRequestMessage, HttpResponseMessage> send) : HttpMessageHandler
    {
        protected override Task<HttpResponseMessage> SendAsync(HttpRequestMessage request,
            CancellationToken cancellation)
        {
            var url = request.RequestUri!;
            Require(url.Host == "example.invalid" && url.AbsolutePath.StartsWith(Root, StringComparison.Ordinal),
                "Wrong repository");
            return Task.FromResult(send(request));
        }
    }

    static HttpClient Client(Func<HttpRequestMessage, HttpResponseMessage> reply) =>
        new(new Responses(reply)) { BaseAddress = new Uri("https://example.invalid" + Root) };

    static HttpResponseMessage Data(object result) => new(HttpStatusCode.OK) { Content = JsonContent.Create(result) };

    static async Task Caches()
    {
        static object Row(int id, string branch, int seconds) =>
            new { id, @ref = branch, last_accessed_at = Cutoff.AddSeconds(seconds) };
        const string closed = "refs/pull/42/merge", open = "refs/pull/420/merge";
        var first = Enumerable.Repeat(Row(1, "refs/heads/main", -5), 96).Concat([
            Row(2, open, -1), Row(3, open, 0), Row(4, closed, 1), Row(5, closed + "/other", -5)
        ]).ToArray();
        var removed = new List<string>();
        int pages = 0, states = 0;
        using var client = Client(request =>
        {
            var url = request.RequestUri!;
            var path = url.AbsolutePath[Root.Length..];
            if (request.Method == HttpMethod.Delete)
            {
                Require(pages == 2, "Deleted a cache during pagination");
                removed.Add(path);
                return new HttpResponseMessage(HttpStatusCode.NoContent);
            }
            Require(request.Method == HttpMethod.Get, "Unexpected cache request");
            if (path == "actions/caches")
            {
                pages++;
                Require(url.Query.Contains("per_page=100") && url.Query.Contains("&page=" + pages) &&
                    !url.Query.Contains("&ref="), "Wrong cache query");
                object[] rows = pages == 1 ? first :
                    [Row(6, closed, -1), Row(7, "refs/pull/42/head", -5), Row(8, open, 1)];
                return Data(new { actions_caches = rows });
            }
            Require(path is "pulls/42" or "pulls/420", "Unexpected PR lookup");
            states++;
            return Data(new { state = path == "pulls/42" ? "closed" : "open" });
        });
        await CacheCleanup.Clean(client, Cutoff);
        Require(states == 2, "Repeated or missing PR state lookup");
        int[] expected = [2, 4, 6];
        Require(removed.Order().SequenceEqual(expected.Select(id => "actions/caches/" + id)),
            "Deleted the wrong caches");
    }

    static async Task UnknownState()
    {
        using var client = Client(request =>
        {
            Require(request.Method == HttpMethod.Get, "Unexpected write for an unknown PR state");
            return request.RequestUri!.AbsolutePath[Root.Length..] switch
            {
                "actions/caches" => Data(new { actions_caches = new[]
                {
                    new { id = 9, @ref = "refs/pull/42/merge", last_accessed_at = Cutoff.AddDays(-1) }
                } }),
                "pulls/42" => Data(new { state = "unknown" }),
                _ => throw new Exception("Unexpected request")
            };
        });
        try
        {
            await CacheCleanup.Clean(client, Cutoff);
            throw new Exception("Accepted unknown PR state");
        }
        catch (InvalidDataException error) when (error.Message == "Unknown PR state.") { checks++; }
    }

    static async Task Status(bool missing)
    {
        int pages = 0, posts = 0;
        using var client = Client(request =>
        {
            var path = request.RequestUri!.PathAndQuery[Root.Length..];
            if (request.Method == HttpMethod.Get)
            {
                pages++;
                Require(path == $"actions/runs/85/artifacts?per_page=100&page={pages}", "Unexpected artifact lookup");
                var names = pages == 1 ? Enumerable.Repeat("proof-cost-1-uncompared-core", 100) :
                    new[] { "proof-cost-2-uncompared-core\n", "proof-cost-2-uncompared-libraries,unknown",
                        "proof-cost-2-uncompared-", "proof-cost-2-uncompared-core,loops,core,loops,core,loops",
                        missing ? "proof-cost-2-uncompared-core,core-replay,core-packages,outlines-components" :
                            "proof-cost-2" };
                return Data(new { artifacts = names.Select(name => new { name }) });
            }
            Require(request.Method == HttpMethod.Post && path == "check-runs", "Unexpected write");
            var payload = request.Content!.ReadFromJsonAsync<JsonElement>().GetAwaiter().GetResult();
            Require(payload.GetProperty("head_sha").GetString() == Head &&
                payload.GetProperty("details_url").GetString() == Repository + "/actions/runs/85/attempts/2" &&
                payload.GetProperty("conclusion").GetString() == "neutral" &&
                payload.GetProperty("output").GetProperty("title").GetString() ==
                    "Not compared: core, core-replay, core-packages, outlines-components",
                "Misattributed proof cost check");
            posts++;
            return new HttpResponseMessage(HttpStatusCode.Created);
        });
        await ProofCostStatus.Report(client, 85, 2, Head, Repository);
        Require(pages == 2 && posts == (missing ? 1 : 0), "Repeated or missing neutral check");
    }

    public static async Task Main()
    {
        await Caches();
        await UnknownState();
        await Status(true);
        await Status(false);
        using var client = Client(_ => throw new Exception("Unexpected API call"));
        try
        {
            await ProofCostStatus.Report(client, 85, 0, Head, Repository);
            throw new Exception("Accepted missing run attempt");
        }
        catch (InvalidDataException) { checks++; }
        Console.WriteLine($"PASS all {checks} privileged workflow checks");
    }
}
