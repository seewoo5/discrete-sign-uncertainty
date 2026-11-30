module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import ForMathlib.Analysis.Fourier.FourierTransform

/-!
# The Fourier transform of a power times a Gaussian

With Mathlib's normalization `𝓕 f ξ = ∫ x, 𝐞 (-(x * ξ)) • f x`, where `𝐞 t = exp (2πit)`, the
Gaussian `x ↦ exp (-π x²)` is its own Fourier transform (`fourier_gaussian_pi`). This file shows
that the Fourier transform of `ψₙ x = (√(2π) x) ^ n * exp (-π x²)` is
`ξ ↦ (-i) ^ n * Heₙ (√(2π) ξ) * exp (-π ξ²)`, where `Heₙ = hermite n` is the `n`-th
probabilists' Hermite polynomial.

The proof is by induction on `n`. Differentiating under the integral sign
(`Real.hasDerivAt_fourier`) and using `-2πi x ψₙ x = -i √(2π) ψₙ₊₁ x` gives
`(𝓕 ψₙ)' = -i √(2π) 𝓕 ψₙ₊₁`. By the recursion
`hermite (n + 1) = X * hermite n - derivative (hermite n)`, the derivative of
`ξ ↦ Heₙ (√(2π) ξ) * exp (-π ξ²)` is `ξ ↦ -√(2π) * Heₙ₊₁ (√(2π) ξ) * exp (-π ξ²)`.

Upstream target: new file `Mathlib/RingTheory/Polynomial/Hermite/Fourier.lean`, next to
`Mathlib/RingTheory/Polynomial/Hermite/Gaussian.lean`.

## Main results

* `Polynomial.fourier_pow_mul_gaussian_eq_hermite_mul_gaussian`:
  `𝓕 (fun x ↦ (√(2π) x) ^ n * exp (-π x²)) ξ = (-i) ^ n * Heₙ (√(2π) ξ) * exp (-π ξ²)`.
-/

public section

open MeasureTheory

open Complex (I)

open scoped FourierTransform Real

namespace Polynomial

/-- `x ↦ (c * x) ^ n * exp (-π x²)` is integrable. -/
private theorem integrable_mul_pow_mul_gaussian (c : ℝ) (n : ℕ) :
    Integrable fun x : ℝ ↦ (c * x) ^ n * rexp (-π * x ^ 2) := by
  simpa only [Real.rpow_natCast, mul_pow, mul_assoc] using
    (integrable_rpow_mul_exp_neg_mul_sq Real.pi_pos
      (neg_one_lt_zero.trans_le (Nat.cast_nonneg n))).const_mul (c ^ n)

/-- The derivative of `ξ ↦ Heₙ (√(2π) ξ) * exp (-π ξ²)` is
`ξ ↦ -√(2π) * Heₙ₊₁ (√(2π) ξ) * exp (-π ξ²)`. -/
private theorem hasDerivAt_aeval_hermite_mul_gaussian (n : ℕ) (ξ : ℝ) :
    HasDerivAt (fun x ↦ aeval (√(2 * π) * x) (hermite n) * rexp (-π * x ^ 2))
      (-√(2 * π) * (aeval (√(2 * π) * ξ) (hermite (n + 1)) * rexp (-π * ξ ^ 2))) ξ := by
  have h₁ : HasDerivAt (fun x : ℝ ↦ √(2 * π) * x) (√(2 * π)) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (√(2 * π))
  have h₂ := ((hermite n).hasDerivAt_aeval (√(2 * π) * ξ)).comp ξ h₁
  have h₃ := ((hasDerivAt_pow 2 ξ).const_mul (-π)).exp
  refine (h₂.mul h₃).congr_deriv ?_
  have hc : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  rw [hermite_succ, map_sub, map_mul, aeval_X]
  simp only [Function.comp_apply, Nat.cast_ofNat]
  linear_combination (ξ * aeval (√(2 * π) * ξ) (hermite n) * rexp (-π * ξ ^ 2)) * hc

/-- Differentiation under the integral sign: the derivative of `𝓕 ψₙ` is `-i √(2π) 𝓕 ψₙ₊₁`,
where `ψₙ x = (√(2π) x) ^ n * exp (-π x²)`. -/
private theorem hasDerivAt_fourier_mul_pow_mul_gaussian (n : ℕ) (ξ : ℝ) :
    HasDerivAt (𝓕 fun x : ℝ ↦ (((√(2 * π) * x) ^ n * rexp (-π * x ^ 2) : ℝ) : ℂ))
      (-(√(2 * π) : ℂ) * I *
        𝓕 (fun x : ℝ ↦ (((√(2 * π) * x) ^ (n + 1) * rexp (-π * x ^ 2) : ℝ) : ℂ)) ξ) ξ := by
  have hc : ((√(2 * π) : ℝ) : ℂ) ^ 2 = 2 * π := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)
  have hc₀ : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * π)).ne'
  have hint (m : ℕ) :
      Integrable fun x : ℝ ↦ (((√(2 * π) * x) ^ m * rexp (-π * x ^ 2) : ℝ) : ℂ) :=
    (integrable_mul_pow_mul_gaussian _ m).ofReal
  have hxint : Integrable fun x : ℝ ↦
      x • (((√(2 * π) * x) ^ n * rexp (-π * x ^ 2) : ℝ) : ℂ) :=
    ((hint (n + 1)).const_mul ((√(2 * π) : ℂ)⁻¹)).congr (.of_forall fun x ↦ by
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
      field_simp
      ring)
  convert Real.hasDerivAt_fourier (hint n) hxint ξ using 1
  rw [← Real.fourier_const_mul]
  congr! 2 with x
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination -(I * x * ((√(2 * π) : ℂ) * x) ^ n * (rexp (-π * x ^ 2) : ℂ)) * hc

/-- The Fourier transform of `x ↦ (√(2π) x) ^ n * exp (-π x²)` is
`ξ ↦ (-i) ^ n * Heₙ (√(2π) ξ) * exp (-π ξ²)`, where `Heₙ = hermite n` is the `n`-th
probabilists' Hermite polynomial. -/
theorem fourier_pow_mul_gaussian_eq_hermite_mul_gaussian (n : ℕ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (((√(2 * π) * x) ^ n * rexp (-π * x ^ 2) : ℝ) : ℂ)) ξ =
      (-I) ^ n * (aeval (√(2 * π) * ξ) (hermite n) : ℂ) * (rexp (-π * ξ ^ 2) : ℂ) := by
  induction n generalizing ξ with
  | zero => simpa using congrFun (fourier_gaussian_pi (b := 1) (by simp)) ξ
  | succ n ih =>
    have hc₀ : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * π)).ne'
    -- Compute the derivative of `𝓕 ψₙ` at `ξ` a second time, from the induction hypothesis.
    have h : HasDerivAt (𝓕 fun x : ℝ ↦ (((√(2 * π) * x) ^ n * rexp (-π * x ^ 2) : ℝ) : ℂ))
        ((-I) ^ n * ((-√(2 * π) * (aeval (√(2 * π) * ξ) (hermite (n + 1)) *
          rexp (-π * ξ ^ 2)) : ℝ) : ℂ)) ξ := by
      have hF : (𝓕 fun x : ℝ ↦ (((√(2 * π) * x) ^ n * rexp (-π * x ^ 2) : ℝ) : ℂ)) =
          fun η ↦ (-I) ^ n * ((aeval (√(2 * π) * η) (hermite n) * rexp (-π * η ^ 2) : ℝ) : ℂ) := by
        funext η
        rw [ih, Complex.ofReal_mul, mul_assoc]
      rw [hF]
      exact (hasDerivAt_aeval_hermite_mul_gaussian n ξ).ofReal_comp.const_mul _
    refine mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 hc₀) Complex.I_ne_zero)
      (((hasDerivAt_fourier_mul_pow_mul_gaussian n ξ).unique h).trans ?_)
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (-(√(2 * π) : ℂ) * (-I) ^ n *
      (aeval (√(2 * π) * ξ) (hermite (n + 1)) : ℂ) * (rexp (-π * ξ ^ 2) : ℂ)) * Complex.I_sq

end Polynomial
