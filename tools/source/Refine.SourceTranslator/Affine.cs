using System.Numerics;

namespace Refine.SourceTranslator;

internal sealed record Affine(BigInteger Constant, IReadOnlyDictionary<string, BigInteger> Terms)
{
    public static Affine Literal(BigInteger value) => new(value, new Dictionary<string, BigInteger>());
    public static Affine Variable(string id) => new(0, new Dictionary<string, BigInteger> { [id] = 1 });
    public BigInteger Coefficient(string id) => Terms.GetValueOrDefault(id);

    public Affine Add(Affine other)
    {
        var terms = Terms.ToDictionary(p => p.Key, p => p.Value);
        foreach (var (id, value) in other.Terms)
        {
            terms[id] = terms.GetValueOrDefault(id) + value;
            if (terms[id] == 0)
                terms.Remove(id);
        }
        return new(Constant + other.Constant, terms);
    }

    public Affine Scale(BigInteger factor) => factor == 0 ? Literal(0)
        : new(Constant * factor, Terms.ToDictionary(p => p.Key, p => p.Value * factor));

    private Affine Normalize()
    {
        var divisor = Terms.Values.Aggregate(BigInteger.Abs(Constant),
            (gcd, value) => BigInteger.GreatestCommonDivisor(gcd, BigInteger.Abs(value)));
        return divisor <= 1 ? this
            : new(Constant / divisor, Terms.ToDictionary(p => p.Key, p => p.Value / divisor));
    }

    private string Key => Constant + ";" +
        string.Join(";", Terms.OrderBy(p => p.Key, StringComparer.Ordinal).Select(p => $"{p.Key}:{p.Value}"));

    public static bool ImpliedNonnegative(Affine target, IEnumerable<Affine> facts)
    {
        // Eliminate real variables from facts plus the integer negation target <= -1.
        // Real infeasibility is sufficient (but not necessary) for integer infeasibility.
        var constraints = facts.Append(target.Scale(-1).Add(Literal(-1))).ToList();
        var variables = constraints.SelectMany(c => c.Terms.Keys).Distinct().ToArray();
        foreach (var variable in variables)
        {
            if (constraints.Any(c => c.Terms.Count == 0 && c.Constant < 0))
                return true;
            var positive = constraints.Where(c => c.Coefficient(variable) > 0).ToArray();
            var negative = constraints.Where(c => c.Coefficient(variable) < 0).ToArray();
            var next = constraints.Where(c => c.Coefficient(variable) == 0).ToList();
            if ((long)positive.Length * negative.Length + next.Count > 2048)
                return false;
            foreach (var p in positive)
                foreach (var q in negative)
                    next.Add(p.Scale(-q.Coefficient(variable)).Add(q.Scale(p.Coefficient(variable))).Normalize());
            constraints = next.DistinctBy(c => c.Key).ToList();
        }
        return constraints.Any(c => c.Terms.Count == 0 && c.Constant < 0);
    }

    public string ToIndex(string sizeId, IReadOnlyList<string> binders)
    {
        var positive = new List<string>();
        var negative = new List<string>();
        if (Constant > 0) positive.Add($".const {Constant}");
        if (Constant < 0) negative.Add($".const {-Constant}");
        foreach (var (id, coefficient) in Terms.OrderBy(p => p.Key, StringComparer.Ordinal))
        {
            var term = id == sizeId ? ".size" : $".bound {binders.ToList().IndexOf(id)}";
            var destination = coefficient > 0 ? positive : negative;
            for (BigInteger i = 0; i < BigInteger.Abs(coefficient); i++)
                destination.Add(term);
        }
        static string Sum(List<string> terms) => terms.Count == 0 ? ".const 0"
            : terms.Skip(1).Aggregate(terms[0], (a, b) => $".add ({a}) ({b})");
        return negative.Count == 0 ? Sum(positive) : $".sub ({Sum(positive)}) ({Sum(negative)})";
    }
}
