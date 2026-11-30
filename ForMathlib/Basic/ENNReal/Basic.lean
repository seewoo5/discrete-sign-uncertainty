module

public import Mathlib.Basic.ENNReal.Basic

/-!
# The fact `(2 : ℝ≥0∞) ≠ ∞`

Mathlib records `1 ≤ 1`, `1 ≤ 2` and `1 ≤ ∞` in `ℝ≥0∞` as `Fact` instances for use with `Lp`
spaces (`fact_one_le_one_ennreal`, `fact_one_le_two_ennreal`, `fact_one_le_top_ennreal`). Some
`Lp` instances also assume `[Fact (p ≠ ∞)]`, notably `MeasureTheory.Lp.SecondCountableTopology`
(in `Mathlib/MeasureTheory/Measure/SeparableMeasure.lean`). Recording `(2 : ℝ≥0∞) ≠ ∞` as a `Fact`
lets these instances apply to `L²`; for example, instance search then shows that `Lp E 2 μ` is
separable for a separable measure `μ` and a separable `E`.

Upstream target: `Mathlib/Basic/ENNReal/Basic.lean`, after `ENNReal.ofNat_ne_top` (the file was
`Mathlib/Data/ENNReal/Basic.lean` before the move), next to `fact_one_le_two_ennreal`.

## Main results

* `fact_two_ne_top_ennreal`: the instance `Fact ((2 : ℝ≥0∞) ≠ ∞)`.
-/

public section

open scoped ENNReal

/-- `(2 : ℝ≥0∞) ≠ ∞`, recorded as a `Fact` for use with `Lp` spaces. -/
instance fact_two_ne_top_ennreal : Fact ((2 : ℝ≥0∞) ≠ ∞) :=
  ⟨ENNReal.ofNat_ne_top⟩
