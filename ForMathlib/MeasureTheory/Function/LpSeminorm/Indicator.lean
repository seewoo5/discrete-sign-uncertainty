module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Indicators of bounded functions on sets of finite measure

A function that is a.e.-strongly measurable and bounded on a set `s` of finite measure has its
indicator `s.indicator f` in `ℒp` for every exponent `p`, including `p = ∞`. This generalizes
`MeasureTheory.memLp_indicator_const` from constants to bounded functions, and is the `ℒp`
analogue of `MeasureTheory.Measure.integrableOn_of_bounded`.

Upstream target: `Mathlib/MeasureTheory/Function/LpSeminorm/Indicator.lean`, after
`memLp_indicator_const`. The proof uses only `memLp_indicator_iff_restrict` from that file and
`MemLp.of_bound` from its import `Mathlib.MeasureTheory.Function.LpSeminorm.Basic`.

## Main results

* `MeasureTheory.memLp_indicator_of_bound`: if `f` is a.e.-strongly measurable on `s`,
  `‖f‖ ≤ C` a.e. on `s` and `μ s ≠ ∞`, then `MemLp (s.indicator f) p μ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞} {μ : Measure α}
  [NormedAddCommGroup E]

/-- If `f` is a.e.-strongly measurable and bounded on a set `s` of finite measure, then the
indicator `s.indicator f` is in `ℒp` for every `p`. Compare `memLp_indicator_const`. -/
theorem memLp_indicator_of_bound {f : α → E} {s : Set α} (hs : NullMeasurableSet s μ)
    (hμs : μ s ≠ ∞) (hf : AEStronglyMeasurable f (μ.restrict s)) (C : ℝ)
    (hfC : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ C) : MemLp (s.indicator f) p μ :=
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  (memLp_indicator_iff_restrict hs).2 (.of_bound hf C hfC)

end MeasureTheory
