# Refine: getting started

This guide is for Windows and PowerShell. It starts with a small C function and
ends with a Lean model and proof templates.

> **Important:** Refine is experimental, not a finished verifier. It supports
> a subset of C-compiled WebAssembly. A generated model or a passing example
> is not a proof that the original C program was translated correctly.

## What Refine does

```text
C function -> Zig compiler -> WebAssembly -> Refine translator -> Lean model
```

The model uses Refine's word-based operations and a configurable cost model.
Refine also generates commented templates for correctness, termination and
time-complexity proofs. You must write those proofs yourself.

## 1. Install the tools

You need:

- The **.NET 8 SDK**, to build and run the C# translator:
  <https://dotnet.microsoft.com/download/dotnet/8.0>
- **Lean and Lake**, installed using `elan`: <https://lean-lang.org/install/>.
  The repository's `lean-toolchain` file selects the required Lean version.
- **Zig 0.17.1**, to compile C to WebAssembly:
  <https://ziglang.org/download/>. Refine checks the version and rejects other
  versions.

Open PowerShell in the repository root: the folder containing `lakefile.toml`
and `lean-toolchain`. Check the tools:

```powershell
dotnet --version
lake --version
```

If Zig is on your `PATH`, check its version:

```powershell
zig version
```

The command must print `0.17.1`. If Zig is not on `PATH`, you can instead set
`REFINE_ZIG` to the full path of `zig.exe`. To set it permanently for your
Windows user, replace the example path below with your actual path and run:

```powershell
[Environment]::SetEnvironmentVariable("REFINE_ZIG", "C:\Tools\zig-0.17.1\zig.exe", "User")
```

Open a new PowerShell window for the change to take effect, then check:

```powershell
& $env:REFINE_ZIG version
```

You do not need to set it again in each window. If both are configured,
`REFINE_ZIG` takes precedence over `PATH`; `--zig PATH` overrides both.

## 2. Prepare Refine

From the repository root, run:

```powershell
lake exe cache get
lake build Refine.Core.Semantics
```

The first command downloads prebuilt Mathlib files. On a fresh setup, these
commands need an internet connection and can take time and disk space.

Build the C# translator:

```powershell
dotnet restore tools\translate\Refine.Translator\Refine.Translator.csproj
dotnet build tools\translate\Refine.Translator\Refine.Translator.csproj --no-restore --no-dependencies
```

The restore is needed on a fresh checkout. For subsequent verification builds,
the second command avoids restoring or rebuilding dependencies.

## 3. Translate the example C function

Open `examples\c\sum.c`. Its `array_sum` function adds the elements of an
integer array. Translate that function:

```powershell
dotnet tools\translate\Refine.Translator\bin\Debug\net8.0\Refine.Translator.dll --c --export array_sum examples\c\sum.c Generated.lean
```

Here, `--export array_sum` selects the C function and `Generated.lean` is the
output file. Open that file to see the translated program and proof templates.

Check that Lean accepts the generated file:

```powershell
lake env lean Generated.lean
```

If translation reports an error, fix the error before using the output. An old
`Generated.lean` from an earlier successful run can still exist after failure.

## 4. Run the model on an example

Open `Generated.lean` and add the following **after the existing contents**:

```lean
open Refine

def input : State 64 :=
  { locals := fun i => if i = 0 then 16 else if i = 1 then 3 else 0
    mem := Generated.initialMemory (fun a =>
      if a = 16 then 3 else if a = 20 then 5 else if a = 24 then 9 else 0) }

#eval match run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction.body input with
  | some (.returned (some v) _, cost) => some (v.toNat, cost)
  | _ => none
```

Save the file and run:

```powershell
lake env lean Generated.lean
```

The output should include `some (17, 419)`: `17` is the result because
`3 + 5 + 9 = 17`, and `419` is the modeled execution cost. The cost can
change if the translation or cost model changes.
Here `16` is the example array's byte address, `3` is its length, and the
values are placed four bytes apart. `500` is the interpreter's execution fuel,
not the algorithm's cost. This is one concrete test, not a proof.

## 5. Try your own C function

Replace the input path and exported function name:

```powershell
dotnet tools\translate\Refine.Translator\bin\Debug\net8.0\Refine.Translator.dll --c --export your_function your_file.c YourModel.lean
lake env lean YourModel.lean
```

For multiple C files, put all their paths before the output file:

```powershell
dotnet tools\translate\Refine.Translator\bin\Debug\net8.0\Refine.Translator.dll --c --export your_function main.c helper.c YourModel.lean
```

Start with self-contained integer algorithms. Arrays, structs, pointers,
integer control flow and `malloc` are supported in tested examples. Comments,
`#include` and other preprocessing are handled by Zig.

Refine does **not** currently support floating-point or SIMD Wasm instructions,
threads, or Wasm host imports such as OS file I/O. There are other limitations:
not every self-contained C program has been verified to translate. Your C code
must use valid inputs and avoid undefined behavior. See
`tools\translate\README.md` for the detailed inventory and memory setup.

## 6. Work on a proof

Near the bottom of a newly generated file, find `Proof template`. It contains
commented skeletons for `inputValid`, `outputCorrect`, `costBound` and
`complexity`, followed by theorem templates for termination, correctness, a
cost bound, and Big-O. The skeletons show the types to fill in; they do not
describe your algorithm yet.

Follow the generated instructions to add the Mathlib import and uncomment
the block. Replace each definition's `sorry` with your input conditions,
desired result or chosen bound, and each theorem's `sorry` with a Lean proof.
A `sorry` is unfinished, even if Lean accepts the file. You may need to adapt
the statements; loop invariants and proof steps are not generated
automatically. Files generated before this change retain the older template.

The default `baseModel` charges for Refine operations, not one charge per Wasm
instruction. `malloc` is currently translated as allocator code; there is no
setting that assigns only `malloc` a fixed cost. Generated models use fixed
64-bit words and 32-bit Wasm memory addresses, so an unbounded Big-O statement
needs additional care.

The interpreter's soundness theorem is proved, but interpreter completeness
and translation correctness are not. A completed proof about the Lean model
therefore does not yet formally establish the same claim about the original C.
