using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;

namespace Nethermind.LeanCIL;

/// <summary>Read-only MCP access over standard input and output to reports selected at launch.</summary>
internal static class InspectionServer
{
    const string Protocol = "2025-11-25";
    const int MaxRequestLength = 16 * 1024;

    enum Session { New, Negotiated, Ready }

    /// <summary>The client can name an obligation, never a file or a command.</summary>
    static object Tool(string name, string description, bool needsId) => new
    {
        name, description,
        annotations = new { readOnlyHint = true, openWorldHint = false },
        inputSchema = new
        {
            type = "object", additionalProperties = false,
            properties = needsId ? (object)new { id = new { type = "string", pattern = "^[0-9a-f]{64}$" } } : new { },
            required = needsId ? new[] { "id" } : Array.Empty<string>()
        }
    };

    static readonly object[] Tools =
    [
        Tool("list_obligations", "Read the current proof goals, diagnostics and any comparison.", false),
        Tool("inspect_obligation", "Look up one goal in the current revision by id.", true)
    ];

    // Consume the whole frame even if it is too long, so a suffix cannot become another request.
    static IEnumerable<string> Requests(TextReader input)
    {
        var line = new StringBuilder();
        while (input.Read() is int ch && ch >= 0)
        {
            if (ch == '\n')
            {
                yield return line.ToString();
                line.Clear();
            }
            else if (line.Length <= MaxRequestLength) line.Append((char)ch);
        }
        if (line.Length > 0) yield return line.ToString();
    }

    internal static void Serve(Func<string?, JsonObject> lookup)
    {
        var state = Session.New;
        using var output = new StreamWriter(Console.OpenStandardOutput(), new UTF8Encoding(false)) { AutoFlush = true };
        using var input = new StreamReader(Console.OpenStandardInput(), Encoding.UTF8);
        foreach (var line in Requests(input))
        {
            JsonNode? id = null;
            void Error(int code, string message) =>
                output.WriteLine(JsonSerializer.Serialize(new { jsonrpc = "2.0", id, error = new { code, message } }));
            void Reply(object result) =>
                output.WriteLine(JsonSerializer.Serialize(new { jsonrpc = "2.0", id, result }));
            if (line.Length > MaxRequestLength || Encoding.UTF8.GetByteCount(line) > MaxRequestLength)
            {
                Error(-32600, "Request exceeds 16 KiB.");
                continue;
            }
            JsonNode? request;
            try { request = JsonNode.Parse(line, documentOptions: new() { AllowDuplicateProperties = false }); }
            catch (JsonException) { Error(-32700, "Invalid JSON."); continue; }
            if (request is not JsonObject body || Text(body["jsonrpc"]) != "2.0" ||
                Text(body["method"]) is not { } method)
            {
                Error(-32600, "Invalid JSON-RPC request.");
                continue;
            }
            if (!body.TryGetPropertyValue("id", out var identifier))
            {
                if (method == "notifications/initialized" && state == Session.Negotiated) state = Session.Ready;
                continue;
            }
            if (identifier is not JsonValue value || !(value.TryGetValue<long>(out _) || Text(value) is not null))
            {
                Error(-32600, "Invalid request id.");
                continue;
            }
            id = identifier;
            if (method == "ping") { Reply(new { }); continue; }
            var parameters = body["params"] as JsonObject;
            if (method == "initialize" && state == Session.New)
            {
                if (Text(parameters?["protocolVersion"]) is null)
                {
                    Error(-32602, "Missing protocol version.");
                    continue;
                }
                state = Session.Negotiated;
                Reply(new
                {
                    protocolVersion = Protocol, capabilities = new { tools = new { } },
                    serverInfo = new { name = "leancil-obligations", version = "1" }
                });
                continue;
            }
            if (state != Session.Ready) { Error(-32600, "Initialize the session first."); continue; }
            if (method == "tools/list") { Reply(new { tools = Tools }); continue; }
            if (method != "tools/call") { Error(-32601, "Unknown method."); continue; }
            var name = Text(parameters?["name"]);
            var arguments = parameters?["arguments"] as JsonObject;
            var key = Text(arguments?["id"]);
            if (parameters?["arguments"] is not (null or JsonObject) || name switch
                {
                    "list_obligations" => arguments is { Count: > 0 },
                    "inspect_obligation" => arguments?.Count != 1 || key?.Length != 64 ||
                        !key.All(char.IsAsciiHexDigitLower),
                    _ => true
                })
            {
                Error(-32602, "Invalid tool name or arguments.");
                continue;
            }
            try
            {
                var data = lookup(key);
                Reply(new { content = new[] { new { type = "text", text = data.ToJsonString() } },
                    structuredContent = data, isError = false });
            }
            catch (Exception error) when (error is IOException or InvalidDataException or UnauthorizedAccessException
                or InvalidOperationException or JsonException or FormatException)
            {
                var text = error is InvalidDataException ? error.Message : "Cannot read the selected report.";
                Reply(new { content = new[] { new { type = "text", text } }, isError = true });
            }
        }
    }

    static string? Text(JsonNode? node) =>
        node is JsonValue value && value.TryGetValue<string>(out var text) ? text : null;
}
