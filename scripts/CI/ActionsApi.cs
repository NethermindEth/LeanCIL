using System.Net.Http.Headers;
using System.Text.Json;
using System.Text.RegularExpressions;

/// <summary>Read GitHub Actions metadata only for the repository running this workflow.</summary>
internal sealed class ActionsApi(string repository, string token, HttpClient client)
{
    static readonly Uri Origin = new("https://api.github.com/");

    internal static HttpClient CreateClient() => new(new SocketsHttpHandler
    {
        AllowAutoRedirect = false, UseCookies = false
    }) { Timeout = TimeSpan.FromSeconds(30) };

    internal JsonElement Read(string path)
    {
        var endpoint = new Uri(Origin, path);
        if (!Regex.IsMatch(repository, @"\A[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\z") ||
            endpoint.Authority != Origin.Authority || endpoint.Scheme != Origin.Scheme ||
            !endpoint.AbsolutePath.StartsWith($"/repos/{repository}/actions/", StringComparison.Ordinal))
            throw new InvalidOperationException("Expected a workflow endpoint in the caller repository.");
        if (token.Length == 0) throw new InvalidOperationException("No Actions read token.");
        var text = CertifiedLibraryDonor.Request(() => Send(endpoint), Thread.Sleep);
        return JsonSerializer.Deserialize<JsonElement>(text);
    }

    (int ExitCode, string Output, string Error) Send(Uri endpoint)
    {
        using var request = new HttpRequestMessage(HttpMethod.Get, endpoint);
        request.Headers.UserAgent.ParseAdd("LeanCIL/1.0");
        request.Headers.Authorization = new AuthenticationHeaderValue("Bearer", token);
        request.Headers.Accept.Add(new MediaTypeWithQualityHeaderValue("application/vnd.github+json"));
        request.Headers.Add("X-GitHub-Api-Version", "2022-11-28");
        try
        {
            using var response = client.Send(request);
            if (!response.IsSuccessStatusCode)
                return (1, "", $"GitHub Actions metadata unavailable (HTTP {(int)response.StatusCode})");
            return (0, response.Content.ReadAsStringAsync().GetAwaiter().GetResult(), "");
        }
        catch (Exception error) when (error is HttpRequestException or OperationCanceledException or IOException)
        {
            return (1, "", "Could not read GitHub Actions metadata.");
        }
    }
}
