module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak sequential compactness of bounded sets in a separable Hilbert space

Every bounded sequence `u` in a separable Hilbert space `E` has a weakly convergent subsequence:
there are `x : E` and a strictly monotone `φ : ℕ → ℕ` with `⟪u (φ n), y⟫ → ⟪x, y⟫` for every
`y : E`. This is the sequential Banach–Alaoglu theorem `WeakDual.isSeqCompact_closedBall`,
applied to the sequence `toDual 𝕜 E ∘ u` in the dual and transported back to `E` through the
Fréchet–Riesz isometry `InnerProductSpace.toDual`.

Upstream target: new file `Mathlib/Analysis/InnerProductSpace/WeakSeqCompact.lean`. The proof
needs both `Mathlib/Analysis/InnerProductSpace/Dual.lean` and
`Mathlib/Analysis/Normed/Module/WeakDual.lean`; neither imports the other, and no Mathlib file
imports both.

## Main results

* `InnerProductSpace.exists_tendsto_inner_subseq_of_norm_le`: a sequence with `‖u n‖ ≤ C` has a
  subsequence `u ∘ φ` and a point `x` with `⟪u (φ n), y⟫ → ⟪x, y⟫` for all `y`.

## TODO

* Remove the separability assumption, by applying the result in the closed span of the sequence
  and using the orthogonal projection onto it.
* State the conclusion as convergence in `WeakSpace 𝕜 E`.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

/-- Every bounded sequence in a separable Hilbert space has a weakly convergent subsequence:
if `‖u n‖ ≤ C` for all `n`, then there are `x` and a strictly monotone `φ` such that
`⟪u (φ n), y⟫ → ⟪x, y⟫` for every `y`. -/
theorem exists_tendsto_inner_subseq_of_norm_le {u : ℕ → E} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ x : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ y : E, Tendsto (fun n ↦ ⟪u (φ n), y⟫_𝕜) atTop (𝓝 ⟪x, y⟫_𝕜) := by
  obtain ⟨a, -, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall 𝕜 E 0 C
    (x := StrongDual.toWeakDual ∘ toDual 𝕜 E ∘ u) (by simpa using hu)
  exact ⟨(toDual 𝕜 E).symm a.toStrongDual, φ, hφ, fun y ↦
    toDual_symm_apply (y := a.toStrongDual) ▸ ((WeakDual.eval_continuous y).tendsto a).comp hlim⟩

end InnerProductSpace
