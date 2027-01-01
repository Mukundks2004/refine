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
    public string? SizeParameter { get; init; }
    public string[] SizeParameters { get; init; } = [];
    public Dictionary<string, ArrayDescription> Arrays { get; init; } = [];
    public Dictionary<string, ArrayDescription> Pointers { get; init; } = [];
    public string[] ScalarParameters { get; init; } = [];
    public string? InputModel { get; init; }
    public required string Model { get; init; }
    public required ComplexityDescription Complexity { get; init; }

    internal bool UsesEntryContract => InputModel is not null;
    internal bool MachineInput => InputModel == "machine";
    internal IEnumerable<string> Sizes => SizeParameter is null
        ? SizeParameters : new[] { SizeParameter }.Concat(SizeParameters);
    internal IEnumerable<KeyValuePair<string, ArrayDescription>> Buffers => Arrays.Concat(Pointers);
    internal LeanClaimDescription? LeanClaim => Complexity.LeanClaim is { } claim && MachineInput
        ? claim with { Predicate = "Bounded" + claim.Predicate, Definition = "BoundedClaim" }
        : Complexity.LeanClaim;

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
        if (input.InputModel is not (null or "machine" or "marked"))
            throw new FrontendException("input_model must be 'machine' or 'marked'");
        if (input.Model != "unit")
            throw new FrontendException("only model 'unit' is supported");
        if (input.Arrays is null || input.Pointers is null || input.SizeParameters is null ||
            input.ScalarParameters is null)
            throw new FrontendException("input bindings must be objects or lists, not null");
        if (!input.UsesEntryContract && (input.Arrays.Count != 1 || input.SizeParameters.Length != 0 ||
            input.Pointers.Count != 0))
            throw new FrontendException("multiple or absent arrays, pointer bindings and additional sizes require input_model");
        if (!input.MachineInput || input.SizeParameter is not null)
            CheckIdentifier(input.SizeParameter, "size_parameter");
        var names = new HashSet<string>(StringComparer.Ordinal);
        void Bind(string name, string field)
        {
            CheckIdentifier(name, field);
            if (!names.Add(name))
                throw new FrontendException($"duplicate input parameter '{name}'");
        }
        foreach (var name in input.Sizes)
            Bind(name, "size parameter");
        foreach (var (name, buffer) in input.Buffers)
        {
            Bind(name, "pointer parameter");
            if (buffer is null || buffer.Access is not ("read_write" or "read_only") ||
                buffer.ElementType is null || !IsElementType(buffer.ElementType))
                throw new FrontendException($"'{name}' requires a supported element_type and read_only or read_write access");
            if (input.Arrays.ContainsKey(name)
                ? buffer.LengthParameter is null || !input.Sizes.Contains(buffer.LengthParameter, StringComparer.Ordinal)
                : buffer.LengthParameter is not null)
                throw new FrontendException($"'{name}': arrays require a declared size as length_parameter; pointers have no length_parameter");
        }
        foreach (var name in input.ScalarParameters)
            Bind(name, "scalar parameter");
        if (input.Complexity is not { Kind: "worst_case_upper", Growth: { Kind: "power", Exponent: >= 0 } } &&
            input.Complexity?.LeanClaim is null)
            throw new FrontendException(
                "complexity must be a worst_case_upper power with nonnegative exponent, or a supported Lean claim");
        if (input.MachineInput && input.Complexity.LeanClaim is null)
            throw new FrontendException("machine inputs require a Lean claim with a pointwise cost bound, not an asymptotic power");
        return input;
    }

    private static bool IsElementType(string type)
    {
        var pointer = Regex.Match(type, @"\A(.+?)\s*(?:\*\s*(?:(?:const|restrict)\s*)*)+\z");
        var element = pointer.Success ? Regex.Replace(pointer.Groups[1].Value, @"\bconst\b", "").Trim() : type;
        return (!pointer.Success && element is "u32" or "i32") ||
            element is "refine_index" or "double" || LeanEmitter.IsIntegralScalar(element) ||
            Regex.IsMatch(element, @"\Astruct [A-Za-z_][A-Za-z_0-9]*\z");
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
    public string? LengthParameter { get; init; }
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

internal sealed record LeanClaimDescription(string Predicate, string Workload, string Definition = "Claim");

internal sealed class GrowthDescription
{
    public required string Kind { get; init; }
    public int? Exponent { get; init; }
}
