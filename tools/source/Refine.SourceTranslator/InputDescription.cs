using System.Text.Json;
using System.Text.Json.Serialization;
using System.Text.RegularExpressions;

namespace Refine.SourceTranslator;

internal sealed class FrontendException(string message) : Exception(message);

internal sealed class InputDescription
{
    public required int Version { get; init; }
    public required string Source { get; init; }
    public required string Entry { get; init; }
    public required string SizeParameter { get; init; }
    public required Dictionary<string, ArrayDescription> Arrays { get; init; }
    public string[] ScalarParameters { get; init; } = [];
    public required string Model { get; init; }
    public required ComplexityDescription Complexity { get; init; }

    public static InputDescription Load(string path)
    {
        var options = new JsonSerializerOptions
        {
            PropertyNamingPolicy = JsonNamingPolicy.SnakeCaseLower,
            UnmappedMemberHandling = JsonUnmappedMemberHandling.Disallow,
        };
        var text = File.ReadAllText(path);
        using var document = JsonDocument.Parse(text);
        CheckDuplicates(document.RootElement, "$");
        var input = JsonSerializer.Deserialize<InputDescription>(text, options)
            ?? throw new FrontendException("metadata must be an object");
        if (input.Version != 1)
            throw new FrontendException("unsupported metadata version; expected 1");
        if (string.IsNullOrWhiteSpace(input.Source))
            throw new FrontendException("source must be a nonempty path");
        CheckIdentifier(input.Entry, "entry");
        CheckIdentifier(input.SizeParameter, "size_parameter");
        if (input.Model != "unit")
            throw new FrontendException("only model 'unit' is supported");
        if (input.Arrays is null || input.Arrays.Count != 1)
            throw new FrontendException("initial metadata requires exactly one array");
        foreach (var (name, array) in input.Arrays)
        {
            CheckIdentifier(name, "array parameter");
            if (array is null || name == input.SizeParameter ||
                array.LengthParameter != input.SizeParameter ||
                !(array.ElementType is "u32" or "refine_index" or "double" ||
                  Regex.IsMatch(array.ElementType ?? "", @"\Astruct [A-Za-z_][A-Za-z_0-9]*\z")) ||
                array.Access is not ("read_write" or "read_only"))
                throw new FrontendException(
                    "array must be read_write or read_only u32, refine_index, double, or a named struct, " +
                    "with length_parameter = size_parameter");
        }
        if (input.ScalarParameters is null)
            throw new FrontendException("scalar_parameters must be an array of C identifiers");
        var names = new HashSet<string>(input.Arrays.Keys, StringComparer.Ordinal) { input.SizeParameter };
        foreach (var name in input.ScalarParameters)
        {
            CheckIdentifier(name, "scalar parameter");
            if (!names.Add(name))
                throw new FrontendException($"duplicate input parameter '{name}'");
        }
        if (input.Complexity is not { Kind: "worst_case_upper", Growth: { Kind: "power", Exponent: >= 0 } } &&
            input.Complexity?.LeanClaim is null)
            throw new FrontendException(
                "complexity must be a worst_case_upper power with nonnegative exponent, or a supported Lean claim");
        return input;
    }

    private static void CheckIdentifier(string? name, string field)
    {
        if (name is null || !Regex.IsMatch(name, @"\A[A-Za-z_][A-Za-z_0-9]*\z"))
            throw new FrontendException($"{field} must name a C identifier");
    }

    private static void CheckDuplicates(JsonElement element, string path)
    {
        if (element.ValueKind != JsonValueKind.Object)
            return;
        var seen = new HashSet<string>(StringComparer.Ordinal);
        foreach (var property in element.EnumerateObject())
        {
            if (!seen.Add(property.Name))
                throw new FrontendException($"duplicate metadata field {path}.{property.Name}");
            CheckDuplicates(property.Value, $"{path}.{property.Name}");
        }
    }
}

internal sealed class ArrayDescription
{
    public required string LengthParameter { get; init; }
    public required string ElementType { get; init; }
    public required string Access { get; init; }
}

internal sealed class ComplexityDescription
{
    public required string Kind { get; init; }
    public required GrowthDescription Growth { get; init; }

    [JsonIgnore]
    public LeanClaimDescription? LeanClaim => Growth is { Kind: "lean", Exponent: null } ? Kind switch
    {
        "worst_case_upper" => new("WorstCaseUpper", "Input"),
        "worst_case_tight" => new("WorstCaseTight", "Input"),
        "amortized_upper" => new("AmortizedUpper", "Sequence"),
        "amortized_tight" => new("AmortizedTight", "Sequence"),
        "expected_upper" => new("ExpectedUpper", "Distribution"),
        "expected_tight" => new("ExpectedTight", "Distribution"),
        _ => null,
    } : null;
}

internal sealed record LeanClaimDescription(string Predicate, string Workload);

internal sealed class GrowthDescription
{
    public required string Kind { get; init; }
    public int? Exponent { get; init; }
}
