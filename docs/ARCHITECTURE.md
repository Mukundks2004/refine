# Refine architecture

Refine is organized in four import layers. Each layer depends only on the layers below it.

1. **Core model**
   - `Refine/Core/Ops.lean`
   - `Refine/Core/CostModel.lean`
   - `Refine/Core/Syntax.lean`
   - `Refine/Core/State.lean`
   - `Refine/Core/Semantics.lean`

2. **Lemma libraries**
   - `Refine/Lemmas/*`
   - `Refine/Routines/*`
   - `Refine/Input/*`

3. **Proof tools**
   - `Refine/Logic/*`

4. **Per-algorithm work**
   - `Refine/Examples/*`
   - Generated translated programs belong in this layer in later phases.

The root module `Refine.lean` imports the completed modules. The C and translator inputs
remain outside the Lean proof dependency graph.
