using System.ComponentModel;
using System.Diagnostics;
using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;

namespace Refine.SourceTranslator;

internal static class Program
{
    private static async Task<int> Main(string[] args)
    {
        string? metadataPath = null;
        try
        {
            var zig = Environment.GetEnvironmentVariable("REFINE_ZIG") ?? "zig";
            var emitLean = false;
            for (var i = 0; i < args.Length; i++)
            {
                if (args[i] == "--help")
                {
                    Console.WriteLine("Usage: Refine.SourceTranslator [--zig PATH] [--emit-lean] INPUT.refine.json");
                    return 0;
                }
                if (args[i] == "--emit-lean")
                    emitLean = true;
                else if (args[i] == "--zig" && i + 1 < args.Length)
                    zig = args[++i];
                else if (args[i].StartsWith('-') || metadataPath is not null)
                    throw new FrontendException("usage: Refine.SourceTranslator [--zig PATH] [--emit-lean] INPUT.refine.json");
                else
                    metadataPath = Path.GetFullPath(args[i]);
            }
            if (metadataPath is null)
                throw new FrontendException("usage: Refine.SourceTranslator [--zig PATH] [--emit-lean] INPUT.refine.json");

            var input = InputDescription.Load(metadataPath);
            var source = Path.GetFullPath(input.Source, Path.GetDirectoryName(metadataPath)
                ?? throw new FrontendException("metadata path has no containing directory"));
            if (!File.Exists(source))
                throw new FrontendException($"source file does not exist: {source}");
            var version = await Run(zig, ["version"]);
            if (version.Output.Trim() != "0.17.1")
                throw new FrontendException($"expected Zig 0.17.1, got '{version.Output.Trim()}'");

            var parsed = await Run(zig,
            [
                "-cc1", "-triple", "wasm32-unknown-unknown-unknown", "-std=c17",
                "-ffreestanding", "-ffp-contract=off",
                "-fsyntax-only", "-ast-dump=json", source,
            ]);
            var ast = JsonNode.Parse(parsed.Output) as JsonObject
                ?? throw new FrontendException("compiler did not return a JSON translation unit");
            var tree = new SourceTree(source, ast);
            var report = tree.Describe(input);
            if (!string.IsNullOrWhiteSpace(parsed.Diagnostics))
                Console.Error.Write(parsed.Diagnostics);
            Console.Write(emitLean ? new LeanEmitter(report).Emit(input)
                : report.ToJsonString(new JsonSerializerOptions { WriteIndented = true }) + "\n");
            return 0;
        }
        catch (Exception ex) when (ex is FrontendException or JsonException or IOException
            or UnauthorizedAccessException or Win32Exception or ArgumentException)
        {
            Console.Error.WriteLine($"{metadataPath ?? "refine"}: error: {ex.Message}");
            return 1;
        }
    }

    private static async Task<(string Output, string Diagnostics)> Run(string executable, string[] arguments)
    {
        var start = new ProcessStartInfo(executable)
        {
            UseShellExecute = false,
            RedirectStandardOutput = true,
            RedirectStandardError = true,
            StandardOutputEncoding = Encoding.UTF8,
            StandardErrorEncoding = Encoding.UTF8,
        };
        foreach (var argument in arguments)
            start.ArgumentList.Add(argument);
        using var process = Process.Start(start)
            ?? throw new FrontendException($"could not start compiler: {executable}");
        var output = process.StandardOutput.ReadToEndAsync();
        var diagnostics = process.StandardError.ReadToEndAsync();
        using var timeout = new CancellationTokenSource(TimeSpan.FromSeconds(60));
        try
        {
            await process.WaitForExitAsync(timeout.Token);
        }
        catch (OperationCanceledException)
        {
            process.Kill(entireProcessTree: true);
            await process.WaitForExitAsync();
            throw new FrontendException("compiler exceeded the 60 second time limit");
        }
        var result = (Output: await output, Diagnostics: await diagnostics);
        if (process.ExitCode != 0)
            throw new FrontendException($"compiler exited with code {process.ExitCode}\n{result.Diagnostics}");
        return result;
    }
}
