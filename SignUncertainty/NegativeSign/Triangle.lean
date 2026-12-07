import ForMathlib.Analysis.Fourier.Inversion
import ForMathlib.Analysis.Fourier.Sinc
import ForMathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import SignUncertainty.LowerBound.WeakFourier
/-!
# The triangle and its Fourier transform

`tri x = (1 - |x|)₊` and `sincSq x = (sin πx / πx)²` form a Fourier pair: `𝓕 tri = sincSq`
and `𝓕 sincSq = tri`. The pair gives the extremal function `sincSq - tri` of `A₋(1)`, which the
proof of Proposition 2.4 of the manuscript perturbs for `s = -1`, and the kernel `tri` of the
smoothed Poisson argument for `A₋(1) ≥ 1`. The value `A₋(1) = 1` is stated in §1.1 of
Gonçalves–Oliveira e Silva–Ramos 2023 (F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos,
*New sign uncertainty principles*, Discrete Analysis 2023, arXiv:2003.10771v4), and the
manuscript cites it from there.
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform

namespace SignUncertainty

/-- The triangle `(1 - |x|)₊`. -/
noncomputable def tri (x : ℝ) : ℝ := max 0 (1 - |x|)

/-- `sinc(πx)² = (sin πx / πx)²`, the Fourier transform of the triangle. -/
noncomputable def sincSq (x : ℝ) : ℝ := Real.sinc (π * x) ^ 2

lemma tri_nonneg (x : ℝ) : 0 ≤ tri x := le_max_left _ _

lemma tri_neg (x : ℝ) : tri (-x) = tri x := by
  simp [tri]

lemma tri_zero : tri 0 = 1 := by
  norm_num [tri]

lemma tri_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : tri x = 0 := max_eq_left (sub_nonpos.2 hx)

lemma tri_eq {x : ℝ} (hx : |x| ≤ 1) : tri x = 1 - |x| := max_eq_right (sub_nonneg.2 hx)

lemma continuous_tri : Continuous tri := continuous_const.max (continuous_const.sub continuous_abs)

lemma decay_tri : Decay tri 2 := fun x ↦ by
  rw [abs_of_nonneg (tri_nonneg x), le_div_iff₀ (by positivity)]
  rcases le_or_gt |x| 1 with h | h
  · rw [tri_eq h]
    nlinarith [abs_nonneg x, sq_abs x]
  · simp [tri_eq_zero h.le]

/-- `tri` is continuous with `(1+x²)⁻¹` decay, hence integrable. -/
lemma integrable_tri : Integrable tri :=
  (integrable_inv_one_add_sq.const_mul 2).mono' continuous_tri.aestronglyMeasurable
    (.of_forall fun x ↦ (decay_tri x).trans_eq (div_eq_mul_inv _ _))

lemma integral_tri : ∫ x, tri x = 1 := Real.integral_max_zero_one_sub_abs

lemma sincSq_nonneg (x : ℝ) : 0 ≤ sincSq x := sq_nonneg _

lemma sincSq_neg (x : ℝ) : sincSq (-x) = sincSq x := by
  simp [sincSq]

lemma sincSq_zero : sincSq 0 = 1 := by
  simp [sincSq]

lemma continuous_sincSq : Continuous sincSq :=
  (Real.continuous_sinc.comp (continuous_const_mul π)).pow 2

lemma decay_sincSq : Decay sincSq 2 := fun x ↦ by
  have hpi : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [abs_of_nonneg (sincSq_nonneg x)]
  refine (Real.sinc_sq_le_two_div_one_add_sq (π * x)).trans ?_
  gcongr 2 / (1 + ?_)
  nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg x)]

lemma integrable_sincSq : Integrable sincSq :=
  Real.integrable_sinc_sq.comp_mul_left' pi_ne_zero

/-- `sincSq x > 0` off the integers. -/
lemma sincSq_pos {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) : 0 < sincSq x := by
  have h : Real.sinc (π * x) ≠ 0 := Real.sinc_ne_zero_iff.2 fun n _ hn ↦
    hx n (mul_left_cancel₀ pi_ne_zero (hn.symm.trans (mul_comm _ _)))
  rw [sincSq]
  positivity

/-- A lower bound near the origin, from `sinc y > 1 - y²/6` for `y ≠ 0`. -/
lemma sincSq_gt {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 10) : 1 - π ^ 2 * x ^ 2 / 2 < sincSq x := by
  have hy0 : 0 < π * x := mul_pos pi_pos h0
  have hy1 : π * x < 1 := by linarith [Real.pi_lt_four, mul_le_mul_of_nonneg_left h1 pi_pos.le]
  have hsinc := Real.one_sub_sq_div_six_lt_sinc hy0.ne'
  have hpos : 0 < 1 - (π * x) ^ 2 / 6 := by nlinarith
  rw [sincSq]
  nlinarith [mul_pos (sub_pos.2 hsinc) (add_pos hpos (hpos.trans hsinc))]

set_option doc.verso true in
/-- A step of the proof of Proposition 2.4 of the manuscript: the function
$`G(x) = \max\{1 - |x|, 0\}` ({lit}`tri`) has $`\hat G(\xi) = (\sin \pi\xi/\pi\xi)^2`
({lit}`sincSq`). -/
@[blueprint "prop:strict-sup.triangle-fourier" (autoDeps := true)]
theorem fourierC_tri (ξ : ℝ) : 𝓕 (fun x ↦ (tri x : ℂ)) ξ = sincSq ξ :=
  Real.fourier_triangle ξ

set_option doc.verso true in
/-- A step of the proof of Proposition 2.4 of the manuscript: the Fourier transform of
$`\hat G(x) = (\sin \pi x/\pi x)^2` is $`G`, by Fourier inversion. -/
@[blueprint "prop:strict-sup.sinc-fourier" (autoDeps := true)]
theorem fourierC_sincSq (ξ : ℝ) : 𝓕 (fun x ↦ (sincSq x : ℂ)) ξ = tri ξ := by
  have h : 𝓕 (fun x ↦ (tri x : ℂ)) = fun ξ ↦ (sincSq ξ : ℂ) := funext fourierC_tri
  have hff := (Complex.continuous_ofReal.comp' continuous_tri).fourier_fourier_eq_of_even
    integrable_tri.ofReal (h ▸ integrable_sincSq.ofReal) fun x ↦ by simp [tri_neg]
  rw [h] at hff
  exact congrFun hff ξ

end SignUncertainty
