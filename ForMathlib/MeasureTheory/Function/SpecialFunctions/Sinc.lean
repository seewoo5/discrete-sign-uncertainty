module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ForMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrability of the square of the sinc function

The function `x ↦ sinc x ^ 2` is integrable on `ℝ` with respect to Lebesgue measure: it is
bounded by `2 / (1 + x ^ 2)` (`Real.sinc_sq_le_two_div_one_add_sq`), and `x ↦ (1 + x ^ 2)⁻¹` is
integrable (`integrable_inv_one_add_sq`). Mathlib's `Real.integrable_sinc` is the integrability
of `sinc` for finite measures.

Upstream target: `Mathlib/MeasureTheory/Function/SpecialFunctions/Sinc.lean`. That file would need
the additional imports `Mathlib.MeasureTheory.Measure.Lebesgue.Basic` (Lebesgue measure on `ℝ`,
for the statement) and `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals` (for
`integrable_inv_one_add_sq`); `Real.sinc_sq_le_two_div_one_add_sq` is in
`ForMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc`.

## Main results

* `Real.integrable_sinc_sq`: `x ↦ sinc x ^ 2` is integrable on `ℝ`. Composing with a dilation
  (`MeasureTheory.Integrable.comp_mul_left'`) gives the integrability of `x ↦ sinc (a * x) ^ 2`
  for `a ≠ 0`.
-/

public section

open MeasureTheory

namespace Real

/-- The function `x ↦ sinc x ^ 2` is integrable on `ℝ`. -/
theorem integrable_sinc_sq : Integrable fun x : ℝ ↦ sinc x ^ 2 :=
  (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop) <| .of_forall fun x ↦ by
    rw [norm_of_nonneg (sq_nonneg _), ← div_eq_mul_inv]
    exact sinc_sq_le_two_div_one_add_sq x

end Real
