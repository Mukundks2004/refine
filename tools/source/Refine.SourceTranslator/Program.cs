using System.ComponentModel;
using System.Diagnostics;
using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;

namespace Refine.SourceTranslator;

internal static class Program
{
    private const int AstMaxDepth = 512;
    private const string Usage =
        "Usage:\n" +
        "  refine generate INPUT.refine.json [--name NAME] [--zig PATH]\n" +
        "  refine check NAME\n" +
        "  Refine.SourceTranslator [--zig PATH] [--emit-lean] INPUT.refine.json";

    private static async Task<int> Main(string[] args)
    {
        string? metadataPath = null;
        try
        {
            var zig = Environment.GetEnvironmentVariable("REFINE_ZIG") ?? "zig";
            var emitLean = false;
            var mode = args.FirstOrDefault() is "generate" or "check" ? args[0] : "";
            string? name = null;
            for (var i = mode.Length == 0 ? 0 : 1; i < args.Length; i++)
            {
                if (args[i] == "--help")
                {
                    Console.WriteLine(Usage);
                    return 0;
                }
                if (args[i] == "--emit-lean" && mode.Length == 0)
                    emitLean = true;
                else if (args[i] == "--zig" && i + 1 < args.Length)
                    zig = args[++i];
                else if (args[i] == "--name" && mode == "generate" && i + 1 < args.Length)
                    name = args[++i];
                else if (mode == "check" && !args[i].StartsWith('-') && name is null)
                    name = args[i];
                else if (args[i].StartsWith('-') || metadataPath is not null)
                    throw new FrontendException(Usage);
                else
                    metadataPath = Path.GetFullPath(args[i]);
            }
            if (mode == "check")
            {
                if (metadataPath is not null)
                    throw new FrontendException(Usage);
                await Workspace.Open(name).Check();
                return 0;
            }
            if (metadataPath is null)
                throw new FrontendException(Usage);

            var metadataHash = mode == "generate" ? Workspace.HashFile(metadataPath) : "";
            var input = InputDescription.Load(metadataPath);
            var workspace = mode == "generate" ? Workspace.Open(name ?? $"F_{input.Entry}") : null;
            var source = Path.GetFullPath(input.Source, Path.GetDirectoryName(metadataPath)
                ?? throw new FrontendException("metadata path has no containing directory"));
            if (!File.Exists(source))
                throw new FrontendException($"source file does not exist: {source}");
            var sourceHash = mode == "generate" ? Workspace.HashFile(source) : "";
            var version = await Run(zig, ["version"]);
            if (version.Output.Trim() != "0.17.1")
                throw new FrontendException($"expected Zig 0.17.1, got '{version.Output.Trim()}'");

            var allocationHeader = FindAllocationHeader();
            var allocationHeaderHash = mode == "generate" && allocationHeader is not null
                ? Workspace.HashFile(allocationHeader) : null;
            string[] include = allocationHeader is null ? [] : ["-I", Path.GetDirectoryName(allocationHeader)!];
            var parsed = await Run(zig,
            [
                "-cc1", "-triple", "wasm32-unknown-unknown-unknown", "-std=c17",
                "-ffreestanding", "-ffp-contract=off",
                .. include,
                "-fsyntax-only", "-ast-dump=json", source,
            ]);
            var ast = JsonNode.Parse(parsed.Output, documentOptions: new JsonDocumentOptions
            {
                MaxDepth = AstMaxDepth + 4,
            }) as JsonObject
                ?? throw new FrontendException("compiler did not return a JSON translation unit");
            var tree = new SourceTree(source, ast, allocationHeader);
            var report = tree.Describe(input);
            if (!string.IsNullOrWhiteSpace(parsed.Diagnostics))
                Console.Error.Write(parsed.Diagnostics);
            if (workspace is not null)
                workspace.Generate(new LeanEmitter(report).Emit(input, workspace.Module),
                    metadataPath, source, metadataHash, sourceHash,
                    tree.UsesAllocationHeader ? allocationHeaderHash : null, input.Complexity.LeanClaim);
            else
                Console.Write(emitLean ? new LeanEmitter(report).Emit(input)
                    : report.ToJsonString(new JsonSerializerOptions
                    {
                        WriteIndented = true,
                        MaxDepth = AstMaxDepth,
                    }) + "\n");
            return 0;
        }
        catch (Exception ex) when (ex is FrontendException or JsonException or IOException
            or UnauthorizedAccessException or Win32Exception or ArgumentException)
        {
            Console.Error.WriteLine($"{metadataPath ?? "refine"}: error: {ex.Message}");
            return 1;
        }
    }

    internal static string? FindAllocationHeader()
    {
        for (var directory = new DirectoryInfo(AppContext.BaseDirectory); directory is not null;
             directory = directory.Parent)
        {
            if (!File.Exists(Path.Combine(directory.FullName, "Refine.lean")))
                continue;
            var path = Path.Combine(directory.FullName, "include", "refine_alloc.h");
            return File.Exists(path) ? path : null;
        }
        return null;
    }

    internal static async Task<(string Output, string Diagnostics)> Run(
        string executable, string[] arguments, string? standardInput = null,
        string? workingDirectory = null, int timeoutSeconds = 60, string label = "compiler")
    {
        var start = new ProcessStartInfo(executable)
        {
            UseShellExecute = false,
            RedirectStandardOutput = true,
            RedirectStandardError = true,
            StandardOutputEncoding = Encoding.UTF8,
            StandardErrorEncoding = Encoding.UTF8,
            RedirectStandardInput = standardInput is not null,
            WorkingDirectory = workingDirectory ?? Directory.GetCurrentDirectory(),
        };
        foreach (var argument in arguments)
            start.ArgumentList.Add(argument);
        using var process = Process.Start(start)
            ?? throw new FrontendException($"could not start {label}: {executable}");
        var output = process.StandardOutput.ReadToEndAsync();
        var diagnostics = process.StandardError.ReadToEndAsync();
        using var timeout = new CancellationTokenSource(TimeSpan.FromSeconds(timeoutSeconds));
        try
        {
            if (standardInput is not null)
            {
                await process.StandardInput.WriteAsync(standardInput.AsMemory(), timeout.Token);
                process.StandardInput.Close();
            }
            await process.WaitForExitAsync(timeout.Token);
        }
        catch (OperationCanceledException)
        {
            process.Kill(entireProcessTree: true);
            await process.WaitForExitAsync();
            throw new FrontendException($"{label} exceeded the {timeoutSeconds} second time limit");
        }
        var result = (Output: await output, Diagnostics: await diagnostics);
        if (process.ExitCode != 0)
            throw new FrontendException($"{label} exited with code {process.ExitCode}\n" +
                (label == "compiler" ? "" : result.Output) + result.Diagnostics);
        return result;
    }
}
