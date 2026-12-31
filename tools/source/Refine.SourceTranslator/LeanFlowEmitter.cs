using System.Text.Json.Nodes;

namespace Refine.SourceTranslator;

internal sealed partial class LeanEmitter
{
    private sealed class SwitchLabels(ScalarType type)
    {
        public ScalarType Type { get; } = type;
        public List<(string Label, int Target)> Cases { get; } = [];
    }

    private SwitchLabels? switchLabels;
    private int nextLabel;

    private static string FlowSequence(IEnumerable<string> commands)
    {
        var result = ".atom .skip";
        foreach (var command in commands.Reverse())
            result = $".seq ({command}) ({result})";
        return result;
    }

    private string FlowStatement(JsonObject node, Scope scope)
    {
        var children = Kids(node);
        switch (Kind(node))
        {
            case "CompoundStmt":
            case "DeclStmt":
                return FlowSequence(children.Select(child => FlowStatement(child, scope)).ToArray());
            case "IfStmt":
                if (children.Length is not (2 or 3))
                    Fail(node, "unsupported conditional shape");
                var test = ScalarExpression(children[0], scope);
                var yes = FlowStatement(children[1], scope);
                var no = children.Length == 3 ? FlowStatement(children[2], scope) : ".atom .skip";
                return $".branch ({test.Text}) ({yes}) ({no})";
            case "WhileStmt":
                if (children.Length != 2)
                    Fail(node, "unsupported while shape");
                return $".loop false (some ({ScalarExpression(children[0], scope).Text})) " +
                    $"({FlowStatement(children[1], scope)}) (.atom .skip)";
            case "DoStmt":
                if (children.Length != 2)
                    Fail(node, "unsupported do-while shape");
                return $".loop true (some ({ScalarExpression(children[1], scope).Text})) " +
                    $"({FlowStatement(children[0], scope)}) (.atom .skip)";
            case "ForStmt":
                if (children.Length != 5 || Kind(children[1]) != "")
                    Fail(node, "unsupported for-loop shape");
                var initial = Kind(children[0]) == "" ? ".atom .skip" : FlowStatement(children[0], scope);
                var condition = Kind(children[2]) == "" ? "none"
                    : $"some ({ScalarExpression(children[2], scope).Text})";
                var step = Kind(children[3]) == "" ? ".atom .skip" : FlowStatement(children[3], scope);
                var body = FlowStatement(children[4], scope);
                return $".seq ({initial}) (.loop false ({condition}) ({body}) ({step}))";
            case "SwitchStmt":
                return FlowSwitch(node, scope);
            case "BreakStmt":
                return ".breakFlow";
            case "ContinueStmt":
                return ".continueFlow";
            case "ReturnStmt":
                if (children.Length == 0)
                    return ".returnFlow";
                if (children.Length == 1)
                    return $".seq (.atom (.scalarEval ({ScalarExpression(children[0], scope).Text}))) .returnFlow";
                Fail(node, "unsupported return shape");
                return "";
            case "CaseStmt":
                if (switchLabels is null || children.Length != 2)
                    Fail(node, "case label is not in a supported switch");
                var target = nextLabel++;
                var label = switchLabels.Type.Marked
                    ? ScalarOperand(children[0], scope) : ScalarExpression(children[0], scope);
                switchLabels.Cases.Add(($"some ({label.Text})", target));
                return $".label {target} ({FlowStatement(children[1], scope)})";
            case "DefaultStmt":
                if (switchLabels is null || children.Length != 1)
                    Fail(node, "default label is not in a supported switch");
                var defaultTarget = nextLabel++;
                switchLabels.Cases.Add(("none", defaultTarget));
                return $".label {defaultTarget} ({FlowStatement(children[0], scope)})";
            default:
                return $".atom ({ScalarStatement(node, scope)})";
        }
    }

    private string FlowSwitch(JsonObject node, Scope scope)
    {
        var children = Kids(node);
        if (children.Length != 2)
            Fail(node, "unsupported switch shape");
        var test = ScalarExpression(children[0], scope);
        if (NeedsJump(children[1], false))
        {
            var previous = switchLabels;
            var current = new SwitchLabels(test.Type);
            switchLabels = current;
            string body;
            try
            {
                body = FlowStatement(children[1], scope);
            }
            finally
            {
                switchLabels = previous;
            }
            var targets = string.Join(", ", current.Cases.Select(arm =>
                $"({arm.Label}, {arm.Target})"));
            return $".switchJump ({test.Text}) [{targets}] ({body})";
        }
        var cases = new List<(string Label, List<string> Statements)>();

        void Add(JsonObject item)
        {
            var parts = Kids(item);
            if (Kind(item) == "CompoundStmt")
            {
                foreach (var child in parts)
                    Add(child);
            }
            else if (Kind(item) == "CaseStmt")
            {
                if (parts.Length != 2)
                    Fail(item, "unsupported switch case");
                var label = test.Type.Marked ? ScalarOperand(parts[0], scope) : ScalarExpression(parts[0], scope);
                cases.Add(($"some ({label.Text})", []));
                Add(parts[1]);
            }
            else if (Kind(item) == "DefaultStmt")
            {
                if (parts.Length != 1)
                    Fail(item, "unsupported default label");
                cases.Add(("none", []));
                Add(parts[0]);
            }
            else
            {
                var statement = FlowStatement(item, scope);
                if (cases.Count != 0)
                    cases[^1].Statements.Add(statement);
            }
        }

        Add(children[1]);
        var arms = string.Join(", ", cases.Select(arm =>
            $"({arm.Label}, {FlowSequence(arm.Statements)})"));
        return $".switch ({test.Text}) [{arms}]";
    }

    private static bool NeedsJump(JsonObject node, bool nested)
    {
        var kind = Kind(node);
        if (kind == "SwitchStmt")
            return false;
        if (nested && kind is "CaseStmt" or "DefaultStmt")
            return true;
        var insideControl = nested || kind is "IfStmt" or "WhileStmt" or "DoStmt" or "ForStmt";
        return Kids(node).Any(child => NeedsJump(child, insideControl));
    }
}
