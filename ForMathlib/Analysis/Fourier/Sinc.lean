module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import ForMathlib.Analysis.Fourier.FourierTransform
import ForMathlib.Analysis.Fourier.Inversion
import ForMathlib.MeasureTheory.Function.SpecialFunctions.Sinc

/-!
# The Fourier transform of the triangle function and of `sinc ^ 2`

The triangle function `x ↦ max 0 (1 - |x|)` and the function `x ↦ sinc (π * x) ^ 2` form a
Fourier pair for Mathlib's normalization `𝓕 f w = ∫ x, e ^ (-2πixw) f x`:
`∫ (1 - |x|)⁺ e ^ (-2πixw) dx = (sin (πw) / (πw)) ^ 2`, and conversely. The triangle function is
even, so its Fourier transform is the cosine transform `2 ∫₀¹ (1 - x) cos (2πxw) dx`, which is an
elementary integral. The converse follows by Fourier inversion, since `sinc ^ 2` is integrable.

Upstream target: new file `Mathlib/Analysis/Fourier/Sinc.lean`, for Fourier transforms involving
`Real.sinc` (compare `Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean` for the
Gaussian).

## Main results

* `Real.integral_max_zero_one_sub_abs`: `∫ x, max 0 (1 - |x|) = 1`.
* `Real.fourier_triangle`:
  `𝓕 (fun x ↦ ((max 0 (1 - |x|) : ℝ) : ℂ)) w = ((sinc (π * w) ^ 2 : ℝ) : ℂ)`.
* `Real.fourier_sinc_sq`:
  `𝓕 (fun x ↦ ((sinc (π * x) ^ 2 : ℝ) : ℂ)) w = ((max 0 (1 - |w|) : ℝ) : ℂ)`.
-/

public section

open MeasureTheory

open scoped FourierTransform Real

namespace Real

/-- `2 ∫₀¹ (1 - x) cos (2πxw) dx = sinc (πw) ^ 2`, also for `w = 0`. -/
private theorem two_mul_integral_one_sub_mul_cos (w : ℝ) :
    2 * ∫ x in (0 : ℝ)..1, (1 - x) * cos (2 * π * x * w) = sinc (π * w) ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · norm_num [intervalIntegral.integral_comp_sub_left fun x : ℝ ↦ x]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (1 - x) * sin (2 * π * x * w) / (2 * π * w) -
        cos (2 * π * x * w) / (2 * π * w) ^ 2) ((1 - x) * cos (2 * π * x * w)) x := by
    intro x _
    have hl := ((hasDerivAt_id' x).const_mul (2 * π)).mul_const w
    convert ((((hasDerivAt_id' x).const_sub 1).mul hl.sin).div_const (2 * π * w)).sub
      (hl.cos.div_const ((2 * π * w) ^ 2)) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    sinc_of_ne_zero (mul_ne_zero pi_ne_zero hw), div_pow, sin_sq_eq_half_sub]
  simp only [sub_self, zero_mul, mul_zero, sin_zero, cos_zero, mul_one, ← mul_assoc]
  field_simp
  ring

/-- `∫ (1 - |x|)⁺ cos (2πxw) dx = 2 ∫₀¹ (1 - x) cos (2πxw) dx`: the integrand is even and
vanishes for `|x| ≥ 1`. -/
private theorem integral_max_zero_one_sub_abs_mul_cos (w : ℝ) :
    ∫ x, max 0 (1 - |x|) * cos (2 * π * x * w) =
      2 * ∫ x in (0 : ℝ)..1, (1 - x) * cos (2 * π * x * w) := by
  have h : (fun x ↦ max 0 (1 - |x|) * cos (2 * π * x * w)) =
      fun x ↦ max 0 (1 - |x|) * cos (2 * π * |x| * w) := funext fun x ↦ by
    rcases abs_choice x with h | h <;> simp [h]
  rw [h, integral_comp_abs (f := fun t ↦ max 0 (1 - t) * cos (2 * π * t * w)),
    intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun x hx ↦ ?_]
  · congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      rw [max_eq_right (sub_nonneg.2 hx.2)]
  · rw [max_eq_left (sub_nonpos.2 (not_le.1 fun h ↦ hx.2 ⟨hx.1, h⟩).le), zero_mul]

/-- The triangle function `x ↦ max 0 (1 - |x|)` is continuous. -/
private theorem continuous_max_zero_one_sub_abs : Continuous fun x : ℝ ↦ max 0 (1 - |x|) :=
  continuous_const.max (continuous_const.sub continuous_abs)

/-- The triangle function `x ↦ max 0 (1 - |x|)` is integrable: it is continuous and vanishes
outside `[-1, 1]`. -/
private theorem integrable_max_zero_one_sub_abs : Integrable fun x : ℝ ↦ max 0 (1 - |x|) :=
  continuous_max_zero_one_sub_abs.integrable_of_hasCompactSupport <|
    HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)) fun _ hx ↦
      max_eq_left <| sub_nonpos.2 (not_le.1 fun h ↦ hx (abs_le.1 h)).le

/-- The triangle function `x ↦ max 0 (1 - |x|)` has integral `1`. -/
theorem integral_max_zero_one_sub_abs : ∫ x : ℝ, max 0 (1 - |x|) = 1 := by
  simpa using (integral_max_zero_one_sub_abs_mul_cos 0).trans (two_mul_integral_one_sub_mul_cos 0)

/-- The **Fourier transform of the triangle function** `x ↦ max 0 (1 - |x|)` is
`w ↦ sinc (π * w) ^ 2`, that is, `∫ (1 - |x|)⁺ e ^ (-2πixw) dx = (sin (πw) / (πw)) ^ 2`. -/
theorem fourier_triangle (w : ℝ) :
    𝓕 (fun x : ℝ ↦ ((max 0 (1 - |x|) : ℝ) : ℂ)) w = ((sinc (π * w) ^ 2 : ℝ) : ℂ) := by
  rw [fourier_real_ofReal_eq_integral_mul_cos (fun x ↦ by simp) integrable_max_zero_one_sub_abs w,
    integral_max_zero_one_sub_abs_mul_cos, two_mul_integral_one_sub_mul_cos]

/-- The **Fourier transform of `x ↦ sinc (π * x) ^ 2`** is the triangle function
`w ↦ max 0 (1 - |w|)`. This follows from `Real.fourier_triangle` by Fourier inversion. -/
theorem fourier_sinc_sq (w : ℝ) :
    𝓕 (fun x : ℝ ↦ ((sinc (π * x) ^ 2 : ℝ) : ℂ)) w = ((max 0 (1 - |w|) : ℝ) : ℂ) := by
  have h : 𝓕 (fun x : ℝ ↦ ((max 0 (1 - |x|) : ℝ) : ℂ)) = fun w ↦ ((sinc (π * w) ^ 2 : ℝ) : ℂ) :=
    funext fourier_triangle
  have hi : Integrable (𝓕 fun x : ℝ ↦ ((max 0 (1 - |x|) : ℝ) : ℂ)) := by
    rw [h]
    exact (integrable_sinc_sq.comp_mul_left' pi_ne_zero).ofReal
  have hff := Continuous.fourier_fourier_eq_of_even
    (Complex.continuous_ofReal.comp' continuous_max_zero_one_sub_abs)
    integrable_max_zero_one_sub_abs.ofReal hi fun x ↦ by simp
  rw [h] at hff
  exact congrFun hff w

end Real
