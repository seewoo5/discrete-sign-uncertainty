import Mathlib
import ForMathlib.Analysis.InnerProductSpace.WeakSeqCompact
import ForMathlib.Basic.ENNReal.Basic
import ForMathlib.MeasureTheory.Function.L2Space
import VersoBlueprint

/-!
# Weak sequential compactness in `L²(ℝ)`

A bounded sequence in `L²(ℝ)` has a weakly convergent subsequence. This is the sequential
Banach–Alaoglu theorem `WeakDual.isSeqCompact_closedBall` for the separable space `L²(ℝ)`,
transported through the Riesz isomorphism `InnerProductSpace.toDual`.
-/

open MeasureTheory Filter Topology
open Informal
open scoped InnerProductSpace

namespace Research.SignUncertainty

set_option doc.verso true in
/-- A step of the proof of Proposition 3.4 (Banach–Alaoglu): a bounded sequence in
$`L^2(\mathbb R)` has a weakly convergent subsequence. -/
@[blueprint "prop:lim-lowerbound.weak-compactness" (autoDeps := true)]
theorem exists_weak_limit (u : ℕ → Lp ℝ 2 (volume : Measure ℝ)) {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C) :
    ∃ F : Lp ℝ 2 (volume : Measure ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ y, Tendsto (fun l => ⟪u (φ l), y⟫_ℝ) atTop (𝓝 ⟪F, y⟫_ℝ) :=
  InnerProductSpace.exists_tendsto_inner_subseq_of_norm_le hu

/-- The `L²` pairing with a concrete square-integrable function is an integral. -/
lemma inner_toLp (F : Lp ℝ 2 (volume : Measure ℝ)) {g : ℝ → ℝ} (hg : MemLp g 2) :
    ⟪F, hg.toLp g⟫_ℝ = ∫ x, F x * g x := by
  simp only [L2.inner_toLp_right, Real.inner_apply]

/-- The `L²` pairing of two concrete square-integrable functions is an integral. -/
lemma inner_toLp_toLp {f g : ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x := by
  simp only [L2.inner_toLp_toLp, Real.inner_apply]

end Research.SignUncertainty
