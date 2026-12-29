using System.Text.Json;

/// <summary>Source declarations and possible premises. Lean parses the snapshots without executing them.</summary>
internal static class ExampleStatements
{
    internal sealed record Statement(string name, string header, string[] premises);
    internal sealed record Change(string name, string? before, string? after, string[] addedPremises);

    /// <summary>Null means the caller must show the source diff instead of matching declarations by name.</summary>
    internal static Change[]? Compare(Statement[]? before, Statement[]? after)
    {
        if (before is null || after is null || !Unique(before) || !Unique(after)) return null;

        var old = before.ToDictionary(statement => statement.name, StringComparer.Ordinal);
        List<Change> changes = [];
        foreach (var statement in after)
        {
            old.Remove(statement.name, out var previous);
            if (previous?.header == statement.header && previous.premises.SequenceEqual(statement.premises)) continue;

            // An extra copy of a premise is still an addition.
            var remaining = previous?.premises.ToList() ?? [];
            var added = statement.premises.Where(p => !remaining.Remove(p) && !IsOmit(p)).ToList();
            // Removing an omit directive can restore a previously included premise.
            added.AddRange(remaining.Where(IsOmit).Select(p => $"removed '{p}'"));
            changes.Add(new(statement.name, previous?.header, statement.header, [.. added]));
        }
        foreach (var deleted in old.Values)
            changes.Add(new(deleted.name, deleted.header, null, []));
        return [.. changes];

        static bool Unique(Statement[] statements) =>
            statements.DistinctBy(statement => statement.name, StringComparer.Ordinal).Count() == statements.Length;

        static bool IsOmit(string premise) => premise.StartsWith("omit ", StringComparison.Ordinal);
    }

    internal const string DirectoryVariable = "LEANCIL_STATEMENT_DIRECTORY";

    /// <summary>Parse both revisions in one Lean process with the checkout's library syntax.</summary>
    internal static Statement[]?[] Parse(string[] sources, Action<string, string> run)
    {
        var folder = Directory.CreateTempSubdirectory("leancil-statements-");
        try
        {
            string FileAt(string name) => Path.Combine(folder.FullName, name);
            var query = FileAt("Statements.lean");
            File.WriteAllText(query, Query);
            for (var i = 0; i < sources.Length; ++i) File.WriteAllText(FileAt($"{i}.input"), sources[i]);
            run(query, folder.FullName);
            return sources.Select((_, i) =>
            {
                var result = FileAt($"{i}.input.json");
                return File.Exists(result) ? JsonSerializer.Deserialize<Statement[]>(File.ReadAllText(result)) : null;
            }).ToArray();
        }
        finally { folder.Delete(recursive: true); }
    }

    const string Query = """
        import Lean
        import CIL

        open Lean

        /-- Preserve spelling, including strings, while dropping comments outside this node. -/
        private def source (node : Syntax) : String :=
          ((node.getSubstring? false false).map (·.toString)).getD ""

        /-- Include nested assumptions, even in a match branch or under a let or quantifier. -/
        private partial def premises (node : Syntax) : Array String := Id.run do
          let mut result := #[]
          if node.isOfKind ``Parser.Term.arrow || node.isOfKind ``Parser.Term.depArrow then
            result := result.push (source node[0])
          if node.isOfKind ``Parser.Term.forall then
            let type := source node[2]
            for binder in node[1].getArgs do
              result := result.push (source binder ++ type)
          else if node.getNumArgs == 5 && node[0].getAtomVal == "∀" then
            -- Bounded quantifiers like ∀ i < n, ... have a separate binder predicate.
            result := result.push (source node[1] ++ " " ++ source node[2])
          return result ++ node.getArgs.flatMap premises

        /-- Written binders and directives that can change the premises of a theorem. -/
        private def extendContext (context : Array String) (cmd : Syntax) : Array String :=
          if cmd.isOfKind ``Parser.Command.variable then context ++ cmd[2].getArgs.map source
          else if cmd.isOfKind ``Parser.Command.include then context.push (source cmd)
          else if cmd.isOfKind ``Parser.Command.omit then
            context ++ cmd[1].getArgs.map (fun binder => "omit " ++ source binder)
          else context

        /-- A command followed by `in` changes only the enclosed declarations. -/
        private partial def declarations (context : Array String) (node : Syntax) :
            Array (Array String × Syntax) :=
          if node.isOfKind ``Parser.Command.declaration then
            if node[1].isOfKind ``Parser.Command.theorem then #[(context, node)] else #[]
          else if node.isOfKind ``Parser.Command.in then
            declarations (extendContext context node[0]) node[2]
          else node.getArgs.flatMap (declarations context)

        /-- Section binders are candidates even when elaboration would omit an unused one. -/
        private def statements (tree : Syntax) : IO (Array Json) := do
          let mut ns := Name.anonymous
          let mut context : Array String := #[]
          let mut scopes : List (Name × Array String) := []
          let mut rows := #[]
          for cmd in tree[1].getArgs do
            if cmd.isOfKind ``Parser.Command.namespace then
              for part in cmd[1].getId.components do
                scopes := (ns, context) :: scopes
                ns := ns ++ part
            else if cmd.isOfKind ``Parser.Command.section then
              for _ in [:max 1 cmd[2][0].getId.getNumParts] do
                scopes := (ns, context) :: scopes
            else if cmd.isOfKind ``Parser.Command.end then
              for _ in [:max 1 cmd[1][0].getId.getNumParts] do
                let (outer, saved) :: rest := scopes | throw (IO.userError "unmatched end")
                ns := outer
                context := saved
                scopes := rest
            else
              context := extendContext context cmd
              for (active, declaration) in declarations context cmd do
                let decl := declaration[1]
                let id := decl[1][0].getId
                let name := if Name.isPrefixOf `_root_ id then
                    id.replacePrefix `_root_ Name.anonymous else ns ++ id
                let sig := decl[2]
                unless sig.isOfKind ``Parser.Command.declSig do
                  throw (IO.userError "unrecognized signature")
                let args := active ++ sig[0].getArgs.map source ++ premises sig[1]
                let modifiers := declaration[0]
                let parts := [source modifiers[2], source modifiers[3], source decl[1], source sig]
                let header := String.intercalate "\n" (active.toList ++ parts.filter (· != ""))
                rows := rows.push <| Json.mkObj [
                  ("name", toJson name.toString), ("header", toJson header), ("premises", toJson args)]
          return rows

        run_cmd do
          let some root ← IO.getEnv "LEANCIL_STATEMENT_DIRECTORY" | throwError "no input directory"
          let env ← getEnv
          for entry in ← System.FilePath.readDir root do
            if entry.fileName.endsWith ".input" then
              try
                let tree ← Parser.testParseFile env entry.path
                let rows ← statements tree
                IO.FS.writeFile (entry.path.toString ++ ".json") (Json.arr rows).compress
              catch error =>
                IO.eprintln s!"{entry.fileName}: {← error.toMessageData.toString}"
        """;
}
