module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Further properties of the sinc function

Elementary facts about the (unnormalized) sinc function, `Real.sinc x = sin x / x` for `x ≠ 0`
and `Real.sinc 0 = 1`: the identity `sin x = x * sinc x`, the zeros of `sinc`, two upper bounds
for `sinc x ^ 2`, and the lower bound `1 - x ^ 2 / 6 ≤ sinc x`, which is the `sinc` analogue of
`Real.one_sub_sq_div_two_le_cos`.

Upstream target: `Mathlib/Analysis/SpecialFunctions/Trigonometric/Sinc.lean`.

## Main results

* `Real.sin_eq_mul_sinc`: `sin x = x * sinc x` for every real `x`.
* `Real.sinc_eq_zero_iff`, `Real.sinc_ne_zero_iff`: the zeros of `sinc` are the nonzero integer
  multiples of `π`.
* `Real.sinc_sq_le_one`: `sinc x ^ 2 ≤ 1`.
* `Real.sinc_sq_le_two_div_one_add_sq`: the decay bound `sinc x ^ 2 ≤ 2 / (1 + x ^ 2)`.
* `Real.one_sub_sq_div_six_lt_sinc`, `Real.one_sub_sq_div_six_le_sinc`: `1 - x ^ 2 / 6 < sinc x`
  for `x ≠ 0`, and `1 - x ^ 2 / 6 ≤ sinc x` for every `x`.
-/

public section

open scoped Real

namespace Real

variable {x : ℝ}

/-- `sin x = x * sinc x` for every real `x`. -/
theorem sin_eq_mul_sinc (x : ℝ) : sin x = x * sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-- The zeros of `sinc` are the nonzero integer multiples of `π`. -/
theorem sinc_eq_zero_iff : sinc x = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ (n : ℝ) * π = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [pi_ne_zero]
  rw [sinc_of_ne_zero hx, div_eq_zero_iff, or_iff_left hx, sin_eq_zero_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_, hn⟩, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rintro rfl
  simp [← hn] at hx

/-- `sinc x ≠ 0` unless `x` is a nonzero integer multiple of `π`. -/
theorem sinc_ne_zero_iff : sinc x ≠ 0 ↔ ∀ n : ℤ, n ≠ 0 → (n : ℝ) * π ≠ x := by
  simp only [Ne, sinc_eq_zero_iff, not_exists, not_and]

/-- `sinc x ^ 2 ≤ 1`. -/
theorem sinc_sq_le_one (x : ℝ) : sinc x ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one x)

/-- The decay bound `sinc x ^ 2 ≤ 2 / (1 + x ^ 2)`. It follows from
`sinc x ^ 2 * (1 + x ^ 2) = sinc x ^ 2 + sin x ^ 2`. -/
theorem sinc_sq_le_two_div_one_add_sq (x : ℝ) : sinc x ^ 2 ≤ 2 / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity), mul_add, mul_one, ← mul_pow, mul_comm (sinc x),
    ← sin_eq_mul_sinc]
  linarith [sinc_sq_le_one x, sin_sq_le_one x]

/-- `1 - x ^ 2 / 6 < sinc x` for `x ≠ 0`, from `x - x ^ 3 / 6 < sin x` for `x > 0`.
Compare `Real.one_sub_sq_div_two_lt_cos`. -/
theorem one_sub_sq_div_six_lt_sinc (hx : x ≠ 0) : 1 - x ^ 2 / 6 < sinc x := by
  wlog hx₀ : 0 < x generalizing x
  · simpa using this (neg_ne_zero.2 hx) (neg_pos.2 (hx.lt_of_le (not_lt.1 hx₀)))
  rw [sinc_of_ne_zero hx, lt_div_iff₀ hx₀]
  linarith [sin_gt_sub_cube hx₀]

/-- `1 - x ^ 2 / 6 ≤ sinc x` for every real `x`. Compare `Real.one_sub_sq_div_two_le_cos`. -/
theorem one_sub_sq_div_six_le_sinc (x : ℝ) : 1 - x ^ 2 / 6 ≤ sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (one_sub_sq_div_six_lt_sinc hx).le

end Real
