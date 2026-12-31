using System.Text;

namespace Refine.SourceTranslator;

internal static class LeanLayout
{
    public static string Format(string command)
    {
        var result = new StringBuilder();
        var parentheses = new Stack<bool>();
        var indent = 2;
        var column = indent;
        string[] constructors = [".account ", ".forRange ", ".seq ", ".ite ", ".set ", ".store ",
            ".scalarIf ", ".scalarEval ", ".scalarStore ", ".skip", ".atom ", ".branch ",
            ".loop ", ".switch ", ".switchJump ", ".label ", ".breakFlow", ".continueFlow", ".returnFlow"];
        void NewLine()
        {
            result.Append('\n').Append(' ', indent);
            column = indent;
        }
        for (var i = 0; i < command.Length; i++)
        {
            var c = command[i];
            if (c == '(')
            {
                var argument = command.AsSpan(i + 1);
                var isCommand = false;
                foreach (var constructor in constructors)
                    if (argument.StartsWith(constructor, StringComparison.Ordinal))
                        isCommand = true;
                parentheses.Push(isCommand);
                result.Append(c);
                column++;
                if (isCommand)
                {
                    indent += 2;
                    NewLine();
                }
            }
            else if (c == ')')
            {
                if (parentheses.Pop())
                {
                    indent -= 2;
                    NewLine();
                }
                result.Append(c);
                column++;
            }
            else if (c == ' ' && i > 0 && command[i - 1] == ',' && column >= 95)
                NewLine();
            else
            {
                result.Append(c);
                column++;
            }
        }
        return result.ToString();
    }
}
