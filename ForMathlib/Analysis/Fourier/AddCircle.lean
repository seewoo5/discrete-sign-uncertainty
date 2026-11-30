module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Analyticity of the Fourier monomials

The Fourier monomial `y ↦ fourier n (y : AddCircle T) = exp (2 π i n y / T)`, viewed as a function
of `y : ℝ`, is real analytic. Hence so is every finite trigonometric sum
`y ↦ ∑ n ∈ S, c n * fourier n (y : AddCircle T)`.

Upstream target: `Mathlib/Analysis/Fourier/AddCircle.lean`, section `deriv`, after
`hasDerivAt_fourier_neg`.

## Main results

* `analyticAt_fourier`, `analyticOnNhd_fourier`: the Fourier monomials are real analytic.
* `analyticOnNhd_sum_fourier`: finite trigonometric sums are real analytic.
-/

public section

open scoped Real

variable (T : ℝ)

/-- The Fourier monomial `y ↦ fourier n (y : AddCircle T)` is real analytic. -/
theorem analyticAt_fourier (n : ℤ) (x : ℝ) :
    AnalyticAt ℝ (fun y : ℝ ↦ fourier n (y : AddCircle T)) x := by
  simp_rw [fourier_coe_apply]
  have h : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (2 * π * Complex.I * n * z / T)) x := by
    fun_prop
  exact h.restrictScalars.comp (Complex.ofRealCLM.analyticAt x)

/-- The Fourier monomial `y ↦ fourier n (y : AddCircle T)` is real analytic. -/
theorem analyticOnNhd_fourier (n : ℤ) {s : Set ℝ} :
    AnalyticOnNhd ℝ (fun y : ℝ ↦ fourier n (y : AddCircle T)) s :=
  fun x _ ↦ analyticAt_fourier T n x

/-- A finite trigonometric sum `y ↦ ∑ n ∈ S, c n * fourier n (y : AddCircle T)` is real
analytic. -/
theorem analyticOnNhd_sum_fourier (S : Finset ℤ) (c : ℤ → ℂ) {s : Set ℝ} :
    AnalyticOnNhd ℝ (fun y : ℝ ↦ ∑ n ∈ S, c n * fourier n (y : AddCircle T)) s :=
  fun x _ ↦ Finset.analyticAt_fun_sum S fun n _ ↦ analyticAt_const.mul (analyticAt_fourier T n x)
