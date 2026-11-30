import Lake
open Lake DSL

-- Mathlib and Verso Blueprint must be built with one Lean toolchain. The Verso
-- Blueprint `v4.35.0` release line is built on Lean `v4.35.0`, and Mathlib
-- `v4.35.0` pins the same ProofWidgets, Plausible and Cli revisions. Bump the
-- toolchain and both pins together.
require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint" @ "v4.35.0"
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

package DiscreteSignUncertainty where
  precompileModules := false
  -- Files here are ordinary (non-`module`) Lean files: `@[blueprint]` needs
  -- `import VersoBlueprint`, which does not use the module system. This silences
  -- the warning Lake emits for each such file that imports Mathlib.
  allowNonModules := true
  leanOptions := #[
    ⟨`experimental.module, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩,
    ⟨`weak.verso.blueprint.math.lint, true⟩
  ]

/-- The formalization. -/
@[default_target]
lean_lib DiscreteSignUncertainty where
  roots := #[`OptimalFunctions, `ForMathlib]

/-- The Verso blueprint: informal chapters linked to the formalization. -/
@[default_target]
lean_lib Blueprint

/-- Comparator challenges: the statements of the main theorems, with `sorry` proofs, over
definitions copied from the formalization (see `README.md`). Not a default target: every
theorem here is a `sorry`. The challenge files repeat shared definitions, so no module
imports two of them. -/
lean_lib Challenge where
  globs := #[.submodules `Challenge]
