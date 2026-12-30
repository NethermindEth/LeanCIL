using System.Net;
using System.Net.Http.Headers;
using System.Text.Json;
using System.Text.RegularExpressions;

/// <summary>Reads workflow inputs and producer metadata from the repository running this workflow.</summary>
internal sealed partial class ActionsApi(string repository, string token, HttpClient client)
{
    [GeneratedRegex(@"\A[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\z")]
    internal static partial Regex RepositoryName { get; }

    static readonly Uri Origin = new("https://api.github.com/");
    static readonly TimeSpan RequestTimeout = TimeSpan.FromSeconds(30);

    internal static HttpClient CreateClient() => new(new SocketsHttpHandler
    {
        AllowAutoRedirect = false, UseCookies = false
    });

    internal JsonElement Read(string path) =>
        JsonSerializer.Deserialize<JsonElement>(Fetch(path, actionsOnly: true));

    internal JsonElement ReadRepository(string path) =>
        JsonSerializer.Deserialize<JsonElement>(Fetch(path, actionsOnly: false));

    internal string JobLog(long job) =>
        Fetch($"repos/{repository}/actions/jobs/{job}/logs", actionsOnly: true, download: true);

    internal bool TryDownload(long artifact, string destination, Action<string> warning)
    {
        try
        {
            Fetch($"repos/{repository}/actions/artifacts/{artifact}/zip",
                actionsOnly: true, download: true, destination);
            return true;
        }
        catch (InvalidOperationException error)
        {
            warning($"Artifact {artifact} unavailable. " + error.Message);
            return false;
        }
    }

    string Fetch(string path, bool actionsOnly, bool download = false, string? destination = null)
    {
        var prefix = $"repos/{repository}/" + (actionsOnly ? "actions/" : "");
        if (!RepositoryName.IsMatch(repository) ||
            !path.StartsWith(prefix, StringComparison.Ordinal) || !Uri.TryCreate(Origin, path, out var endpoint) ||
            !endpoint.AbsolutePath.StartsWith("/" + prefix, StringComparison.Ordinal))
            throw new InvalidOperationException("Expected an API endpoint in the caller repository.");
        if (string.IsNullOrWhiteSpace(token)) throw new InvalidOperationException("No Actions read token.");
        return Request(() => Send(endpoint, download, destination), Thread.Sleep);
    }

    /// <summary>Retries transient HTTP failures at most twice. Failed responses never supply evidence.</summary>
    internal static string Request(Func<(int Status, string Body)> send, Action<TimeSpan> delay)
    {
        const int maximumAttempts = 3;
        for (var attempt = 1; ; attempt++)
        {
            var (status, body) = send();
            if (status == 200) return body;
            if (attempt == maximumAttempts || status is not (408 or 429 or 500 or 502 or 503 or 504))
                throw new InvalidOperationException(status == 0
                    ? "Could not read GitHub Actions data." : $"GitHub request failed (HTTP {status}).");
            delay(TimeSpan.FromSeconds(attempt));
        }
    }

    (int Status, string Body) Send(Uri endpoint, bool download, string? destination)
    {
        using var timeout = new CancellationTokenSource(RequestTimeout);
        var cancellation = timeout.Token;
        using var request = new HttpRequestMessage(HttpMethod.Get, endpoint);
        request.Headers.UserAgent.ParseAdd("LeanCIL/1.0");
        request.Headers.Authorization = new AuthenticationHeaderValue("Bearer", token);
        request.Headers.Accept.Add(new MediaTypeWithQualityHeaderValue("application/vnd.github+json"));
        request.Headers.Add("X-GitHub-Api-Version", "2022-11-28");
        try
        {
            const HttpCompletionOption options = HttpCompletionOption.ResponseHeadersRead;
            using var response = client.Send(request, options, cancellation);
            if (!download || response.StatusCode != HttpStatusCode.Redirect ||
                response.Headers.Location is not { IsAbsoluteUri: true, Scheme: "https", UserInfo: "" } storage)
                return ReadBody(response, destination, cancellation);

            // Only the API can name a storage URL. Never send the job token to storage or follow a second hop.
            using var fetch = new HttpRequestMessage(HttpMethod.Get, storage);
            using var result = client.Send(fetch, options, cancellation);
            return ReadBody(result, destination, cancellation);
        }
        catch (Exception error) when (error is HttpRequestException or OperationCanceledException or IOException)
        {
            // Exception messages can include a signed storage URL.
            return (0, "");
        }
    }

    static (int Status, string Body) ReadBody(HttpResponseMessage response, string? destination,
        CancellationToken cancellation)
    {
        if (response.StatusCode != HttpStatusCode.OK) return ((int)response.StatusCode, "");
        if (destination is null)
            return (200, response.Content.ReadAsStringAsync(cancellation).GetAwaiter().GetResult());
        using var output = File.Create(destination);
        response.Content.CopyToAsync(output, cancellation).GetAwaiter().GetResult();
        return (200, "");
    }
}
