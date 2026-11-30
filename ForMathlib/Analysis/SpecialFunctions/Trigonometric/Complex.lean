module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Equal vertex cosines and a factorization of `cos θ - cos φ`

* Two vertices `a, b` of the regular `M`-gon have the same cosine iff `a ≡ ±b (mod M)`.
* On the unit circle, `2 e^{iθ} (cos θ - cos φ) = (1 - e^{iφ} e^{iθ}) (1 - e^{-iφ} e^{iθ})`.
  This writes a product of factors `cos θ - cos φⱼ` as a product of two polynomials in `e^{iθ}`.

Upstream target: `Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean`, after
`Real.cos_eq_cos_iff`.

## Main results

* `Real.cos_two_pi_div_eq_iff`
* `Complex.two_mul_exp_mul_cos_sub_cos`
-/

public section

open scoped Real

namespace Real

/-- Two vertices of the regular `M`-gon have the same cosine iff they agree up to sign
modulo `M`. -/
theorem cos_two_pi_div_eq_iff {M : ℕ} (hM : M ≠ 0) (a b : ℤ) :
    cos (2 * π * a / M) = cos (2 * π * b / M) ↔ (M : ℤ) ∣ a - b ∨ (M : ℤ) ∣ a + b := by
  rw [cos_eq_cos_iff, exists_or, dvd_sub_comm]
  refine or_congr (exists_congr fun k ↦ ?_) (exists_congr fun k ↦ ?_) <;>
  · rw [← @Int.cast_inj ℝ]
    push_cast
    field_simp
    constructor <;> intro <;> linarith

end Real

namespace Complex

/-- `2 e^{iθ} (cos θ - cos φ) = (1 - e^{iφ} e^{iθ}) (1 - e^{-iφ} e^{iθ})`. -/
theorem two_mul_exp_mul_cos_sub_cos (θ φ : ℝ) :
    2 * exp (θ * I) * ((Real.cos θ - Real.cos φ : ℝ) : ℂ) =
      (1 - exp (φ * I) * exp (θ * I)) * (1 - exp (-φ * I) * exp (θ * I)) := by
  have h (x : ℝ) : exp (x * I) * exp (-x * I) = 1 := by simp [← exp_add]
  push_cast [cos]
  linear_combination h θ - exp (θ * I) ^ 2 * h φ

end Complex
