using System.ComponentModel;
using System.Diagnostics;

namespace Refine.Translator;

internal static class Program
{
    private const string SupportedZigVersion = "0.17.1";

    private static int Main(string[] args)
    {
        try
        {
            bool assumeInBounds = false;
            bool compileC = false;
            bool compileRust = false;
            string? configuredZig = Environment.GetEnvironmentVariable("REFINE_ZIG");
            string zig = string.IsNullOrWhiteSpace(configuredZig) ? "zig" : configuredZig;
            string? export = null;
            var paths = new List<string>();
            for (int i = 0; i < args.Length; i++)
            {
                if (args[i] == "--assume-in-bounds")
                    assumeInBounds = true;
                else if (args[i] == "--c")
                    compileC = true;
                else if (args[i] == "--rust")
                    compileRust = true;
                else if (args[i] == "--zig" && i + 1 < args.Length)
                    zig = args[++i];
                else if (args[i] == "--export" && i + 1 < args.Length)
                    export = args[++i];
                else if (args[i].StartsWith('-'))
                    throw new TranslationException($"unknown or incomplete option: {args[i]}");
                else
                    paths.Add(args[i]);
            }
            if (compileC && compileRust)
                throw new TranslationException("--c and --rust cannot be combined");
            if (paths.Count < 2 || (!compileC && paths.Count != 2))
                throw new TranslationException(
                    "usage: Refine.Translator [--c|--rust] [--zig PATH] [--assume-in-bounds] [--export NAME] input [more-c-inputs...] output.lean");
            if (compileC && export is null)
                throw new TranslationException("--c requires --export NAME");
            byte[] wasm;
            if (compileC || compileRust)
            {
                string temporaryWasm = Path.Combine(Path.GetTempPath(), $"refine-{Guid.NewGuid():N}.wasm");
                string temporaryTag = temporaryWasm + ".s";
                try
                {
                    if (compileC)
                    {
                        ValidateZigVersion(zig);
                        File.WriteAllText(temporaryTag, ".globl __c_longjmp\n.tagtype __c_longjmp i32\n__c_longjmp:\n");
                        var compilerArgs = new List<string>
                        {
                            "cc", "-target", "wasm32-wasi", "-mexec-model=reactor", "-Oz",
                            "-mexception-handling", "-mllvm", "-wasm-enable-sjlj", $"-Wl,--export={export}"
                        };
                        compilerArgs.AddRange(paths.Take(paths.Count - 1));
                        compilerArgs.AddRange([temporaryTag, "-lc", "-o", temporaryWasm]);
                        RunCompiler(zig, [.. compilerArgs]);
                    }
                    else
                        RunCompiler("rustc", ["--target", "wasm32-unknown-unknown", "--edition", "2021",
                            "--crate-type", "cdylib", "-C", "opt-level=1", "-C", "panic=abort",
                            paths[0], "-o", temporaryWasm]);
                    wasm = File.ReadAllBytes(temporaryWasm);
                }
                finally
                {
                    if (File.Exists(temporaryWasm)) File.Delete(temporaryWasm);
                    if (File.Exists(temporaryTag)) File.Delete(temporaryTag);
                }
            }
            else wasm = File.ReadAllBytes(paths[0]);
            string result = WasmTranslator.Translate(wasm, assumeInBounds, export, compileC);
            File.WriteAllText(paths[^1], result, new System.Text.UTF8Encoding(false));
            return 0;
        }
        catch (Exception ex) when (ex is TranslationException or IOException or UnauthorizedAccessException or Win32Exception)
        {
            Console.Error.WriteLine($"translation failed: {ex.Message}");
            return 1;
        }
    }

    private static void ValidateZigVersion(string executable)
    {
        var start = new ProcessStartInfo(executable)
        {
            UseShellExecute = false,
            RedirectStandardOutput = true
        };
        start.ArgumentList.Add("version");
        using Process process = Process.Start(start)
            ?? throw new TranslationException($"could not start compiler: {executable}");
        string version = process.StandardOutput.ReadToEnd().Trim();
        process.WaitForExit();
        if (process.ExitCode != 0)
            throw new TranslationException($"could not determine Zig version (exit {process.ExitCode})");
        if (version != SupportedZigVersion)
            throw new TranslationException($"Zig {SupportedZigVersion} is required; found {version}");
    }

    private static void RunCompiler(string executable, string[] arguments)
    {
        var start = new ProcessStartInfo(executable) { UseShellExecute = false };
        foreach (string argument in arguments) start.ArgumentList.Add(argument);
        using Process process = Process.Start(start)
            ?? throw new TranslationException($"could not start compiler: {executable}");
        process.WaitForExit();
        if (process.ExitCode != 0)
            throw new TranslationException($"compiler {executable} exited with code {process.ExitCode}");
    }
}

internal sealed class TranslationException(string message) : Exception(message);
