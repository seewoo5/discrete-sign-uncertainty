import SignUncertainty.UpperBound.Strict
import SignUncertainty.LowerBound.WeakFourier
/-!
# Strict functions for the negative sign

Let `g` be a real even `-1`-eigenfunction with `g(0) = 0`, `g ≥ 0` on `|x| ≥ 1`, and `g > 0` on
`(0, 1/10]`; the extremal function `Ĝ - G` of `A₋(1)`, with `G(x) = max{1 - |x|, 0}`, is one. For
`0 < a ≤ 1/10`, since `ĝ = -g`, the Fourier transform exchanges `g(· - a) + g(· + a)` and
`2 cos(2πa·) g` up to sign, so

`h₁ = g(· - a) + g(· + a) + (4 + 2 cos(2πa·)) g`

satisfies `ĥ₁ = -h₁`, `h₁(0) = 2g(a) > 0`, and `h₁ ≥ 0` on `|x| ≥ 1 + a`. This is the averaging
of Proposition 3 of Gonçalves–Oliveira e Silva–Ramos 2021 (F. Gonçalves, D. Oliveira e Silva,
J. P. G. Ramos, *On regularity and mass concentration phenomena for the sign uncertainty
principle*, J. Geom. Anal. 31 (2021), arXiv:2003.10765v2), applied with `s = -1` to an explicit
minimizer; no Schwartz regularization is needed for the `O((1+x²)⁻¹)` decay class.

Strict positivity of the tail comes from the Gaussian `-1`-eigenfunction
`h₂ = e^{-πx²/4} - 2e^{-4πx²}`, which has `h₂(0) = -1` and `h₂ > 0` on `|x| ≥ 1`. The strict
function is `h = h₁ + g(a) h₂`, with value `g(a) > 0` at the origin. This is the proof of
Proposition 2.4 of the manuscript for `s = -1`; for `s = +1` it adds a Gaussian to a
strict-origin function.
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform

namespace SignUncertainty

/-- A continuous function with `(1+x²)⁻¹` decay is integrable. -/
private lemma integrable_of_decay' {g : ℝ → ℝ} (hc : Continuous g) {C : ℝ} (hd : Decay g C) :
    Integrable g :=
  (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
    (.of_forall fun x ↦ (hd x).trans_eq (div_eq_mul_inv _ _))

/-- Translation keeps `(1+x²)⁻¹` decay: `|g(x + b)| ≤ 2(1+b²)C/(1+x²)`, from
`1 + x² ≤ 2(1+b²)(1+(x+b)²)`. -/
private lemma abs_comp_add_le_of_decay {g : ℝ → ℝ} {C : ℝ} (hd : Decay g C) (b x : ℝ) :
    |g (x + b)| ≤ 2 * (1 + b ^ 2) * C / (1 + x ^ 2) := by
  refine (hd (x + b)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [decay_nonneg hd, sq_nonneg (x + 2 * b), mul_nonneg (sq_nonneg b) (sq_nonneg (x + b))]

/-- An integrable function times a continuous cosine is integrable. -/
private lemma integrable_mul_cos {h : ℝ → ℝ} (hh : Integrable h) {φ : ℝ → ℝ}
    (hφ : Continuous φ) : Integrable fun x ↦ h x * Real.cos (φ x) :=
  hh.mul_bdd (by fun_prop) (.of_forall fun _ ↦ Real.abs_cos_le_one _)

/-- Linearity of the cosine transform on integrable functions. -/
private lemma cosTransform_add_mul {u v : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v)
    (c ξ : ℝ) : cosTransform (u + c • v) ξ = cosTransform u ξ + c * cosTransform v ξ := by
  simp only [cosTransform, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc c]
  rw [integral_add (integrable_mul_cos hu (by fun_prop))
    ((integrable_mul_cos hv (by fun_prop)).const_mul c), integral_const_mul]

/-- The Gaussian `e^{-πbx²}` has cosine transform `b^{-1/2} e^{-πξ²/b}`. -/
private lemma cosTransform_gaussian {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    cosTransform (fun x ↦ Real.exp (-π * b * x ^ 2)) ξ =
      1 / √b * Real.exp (-π / b * ξ ^ 2) := by
  have hi : Integrable fun x ↦ Real.exp (-π * b * x ^ 2) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (show 0 < π * b by positivity)
  apply Complex.ofReal_injective
  push_cast [← fourierC_eq_cosTransform (fun x ↦ by rw [neg_sq]) hi, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow hb.le]
  rw [fourier_gaussian_pi (by simpa using hb)]

/-- The Gaussian `-1`-eigenfunction `h₂ = e^{-πx²/4} - 2e^{-4πx²}`: `h₂(0) = -1` and `h₂ > 0` on
`|x| ≥ 1`. -/
private lemma exists_gauss_minus : ∃ h₂ : ℝ → ℝ, Continuous h₂ ∧ (∀ x, h₂ (-x) = h₂ x) ∧
    Decay h₂ 4 ∧ (∀ ξ, cosTransform h₂ ξ = -h₂ ξ) ∧ h₂ 0 = -1 ∧ ∀ x, 1 ≤ |x| → 0 < h₂ x := by
  have hpi := Real.pi_gt_three
  have hi1 : Integrable fun x ↦ Real.exp (-π * (1 / 4) * x ^ 2) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (show 0 < π * (1 / 4) by positivity)
  have hi2 : Integrable fun x ↦ Real.exp (-π * 4 * x ^ 2) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (show 0 < π * 4 by positivity)
  refine ⟨(fun x ↦ Real.exp (-π * (1 / 4) * x ^ 2)) + (-2 : ℝ) • fun x ↦ Real.exp (-π * 4 * x ^ 2),
    by fun_prop, fun x ↦ by simp, fun x ↦ ?_, fun ξ ↦ ?_, by norm_num, fun x hx ↦ ?_⟩
  all_goals simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · have hx : 0 < 1 + x ^ 2 := by positivity
    have k1 : Real.exp (-π * (1 / 4) * x ^ 2) * (1 + x ^ 2) ≤ 2 := by
      rw [neg_mul, neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      nlinarith [Real.add_one_le_exp (π * (1 / 4) * x ^ 2), sq_nonneg x]
    have k2 : Real.exp (-π * 4 * x ^ 2) * (1 + x ^ 2) ≤ 1 := by
      rw [neg_mul, neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      nlinarith [Real.add_one_le_exp (π * 4 * x ^ 2), sq_nonneg x]
    rw [le_div_iff₀ hx, ← abs_of_pos hx, ← abs_mul, abs_le]
    constructor <;> linarith [mul_pos (Real.exp_pos (-π * (1 / 4) * x ^ 2)) hx,
      mul_pos (Real.exp_pos (-π * 4 * x ^ 2)) hx]
  · rw [cosTransform_add_mul hi1 hi2, cosTransform_gaussian (by norm_num),
      cosTransform_gaussian (by norm_num)]
    ring_nf
  · have hbig : 2 < Real.exp (15 * π / 4 * x ^ 2) := by
      linarith [Real.add_one_le_exp (15 * π / 4 * x ^ 2),
        mul_le_mul_of_nonneg_left ((one_le_sq_iff_one_le_abs x).2 hx) Real.pi_pos.le]
    rw [show -π * (1 / 4) * x ^ 2 = -π * 4 * x ^ 2 + 15 * π / 4 * x ^ 2 by ring, Real.exp_add]
    linarith [mul_lt_mul_of_pos_left hbig (Real.exp_pos (-π * 4 * x ^ 2))]

private lemma exists_averaged_aux {g h₁ : ℝ → ℝ} (hgi : Integrable g)
    (hF : ∀ ξ, cosTransform g ξ = -g ξ) {a : ℝ}
    (hh₁ : ∀ x, h₁ x = g (x - a) + g (x + a) + (4 + 2 * Real.cos (2 * π * x * a)) * g x) (ξ : ℝ) :
    cosTransform h₁ ξ = -h₁ ξ := by
  have i₀ (φ : ℝ → ℝ) (hφ : Continuous φ) := integrable_mul_cos hgi hφ
  have i₁ (φ : ℝ → ℝ) (hφ : Continuous φ) : Integrable fun x ↦ g (x - a) * Real.cos (φ x) :=
    integrable_mul_cos (hgi.comp_sub_right a) hφ
  have i₂ (φ : ℝ → ℝ) (hφ : Continuous φ) : Integrable fun x ↦ g (x + a) * Real.cos (φ x) :=
    integrable_mul_cos (hgi.comp_add_right a) hφ
  have e₁ := integral_sub_right_eq_self (μ := volume)
    (fun y ↦ g y * Real.cos (2 * π * (y + a) * ξ)) a
  have e₂ := integral_add_right_eq_self (μ := volume)
    (fun y ↦ g y * Real.cos (2 * π * (y - a) * ξ)) a
  simp only [sub_add_cancel, add_sub_cancel_right] at e₁ e₂
  have key (x : ℝ) : h₁ x * Real.cos (2 * π * x * ξ) = g (x - a) * Real.cos (2 * π * x * ξ) +
      g (x + a) * Real.cos (2 * π * x * ξ) + (4 * (g x * Real.cos (2 * π * x * ξ)) +
      g x * Real.cos (2 * π * x * (ξ - a)) + g x * Real.cos (2 * π * x * (ξ + a))) := by
    rw [hh₁, mul_sub, mul_add, Real.cos_sub, Real.cos_add]
    ring
  have h12 (y : ℝ) : g y * Real.cos (2 * π * (y + a) * ξ) + g y * Real.cos (2 * π * (y - a) * ξ) =
      2 * Real.cos (2 * π * ξ * a) * (g y * Real.cos (2 * π * y * ξ)) := by
    rw [← mul_add, Real.cos_add_cos]
    ring_nf
  simp only [cosTransform] at hF ⊢
  simp (disch := fun_prop) only [key, integral_add, integral_const_mul]
  rw [e₁, e₂, ← integral_add (i₀ _ (by fun_prop)) (i₀ _ (by fun_prop))]
  simp only [h12, integral_const_mul, hF, hh₁]
  ring

/-- The averaging of Proposition 3 of Gonçalves–Oliveira e Silva–Ramos 2021 for `s = -1`: from a
`-1`-eigenfunction `g` with `g(0) = 0` and `g ≥ 0` on `|x| ≥ 1`, the function
`h₁ = g(· - a) + g(· + a) + 4g + 2 cos(2πa·) g` is a `-1`-eigenfunction with `h₁(0) = 2g(a)` and
`h₁ ≥ 0` on `|x| ≥ 1 + a`. -/
private lemma exists_averaged {g : ℝ → ℝ} (hc : Continuous g) (he : ∀ x, g (-x) = g x)
    {C : ℝ} (hd : Decay g C) (hF : ∀ ξ, cosTransform g ξ = -g ξ) (h0 : g 0 = 0)
    (htail : ∀ x, 1 ≤ |x| → 0 ≤ g x) {a : ℝ} (ha0 : 0 < a) :
    ∃ h₁ : ℝ → ℝ, Continuous h₁ ∧ (∀ x, h₁ (-x) = h₁ x) ∧ (∃ C', Decay h₁ C') ∧
      (∀ ξ, cosTransform h₁ ξ = -h₁ ξ) ∧ h₁ 0 = 2 * g a ∧ ∀ x, 1 + a ≤ |x| → 0 ≤ h₁ x := by
  have hgi : Integrable g := integrable_of_decay' hc hd
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ → ℝ, ∀ x,
      h₁ x = g (x - a) + g (x + a) + (4 + 2 * Real.cos (2 * π * x * a)) * g x := ⟨_, fun _ ↦ rfl⟩
  have hh₁e : ∀ x, h₁ (-x) = h₁ x := fun x ↦ by
    rw [hh₁, hh₁, show -x - a = -(x + a) by ring, show -x + a = -(x - a) by ring, he, he, he,
      mul_neg, neg_mul, Real.cos_neg, add_comm (g (x + a))]
  have hh₁d : Decay h₁ (4 * (1 + a ^ 2) * C + 6 * C) := fun x ↦ by
    have := Real.neg_one_le_cos (2 * π * x * a)
    have := Real.cos_le_one (2 * π * x * a)
    calc |h₁ x| ≤ |g (x - a)| + |g (x + a)| + |4 + 2 * Real.cos (2 * π * x * a)| * |g x| := by
          rw [hh₁, ← abs_mul]
          exact abs_add_three _ _ _
      _ ≤ 2 * (1 + (-a) ^ 2) * C / (1 + x ^ 2) + 2 * (1 + a ^ 2) * C / (1 + x ^ 2) +
            6 * (C / (1 + x ^ 2)) := by
          gcongr
          exacts [abs_comp_add_le_of_decay hd _ x, abs_comp_add_le_of_decay hd _ x,
            abs_le.2 ⟨by linarith, by linarith⟩, hd x]
      _ = _ := by ring
  refine ⟨h₁, by rw [funext hh₁]; fun_prop, hh₁e, ⟨_, hh₁d⟩, exists_averaged_aux hgi hF hh₁,
    by simp [hh₁, he, h0, two_mul], fun x hx ↦ ?_⟩
  have := Real.neg_one_le_cos (2 * π * x * a)
  rw [hh₁]
  exact add_nonneg (add_nonneg (htail _ (by linarith [abs_sub_abs_le_abs_sub x a, abs_of_pos ha0]))
    (htail _ (by linarith [abs_sub_abs_le_abs_add x a, abs_of_pos ha0])))
    (mul_nonneg (by linarith) (htail _ (by linarith)))

set_option doc.verso true in
/-- The averaging step of the proof of Proposition 2.4 of the manuscript for $`s = -1`. Let $`g` be
continuous, even and $`O((1+x^2)^{-1})`, with $`\hat g = -g`, $`g(0) = 0`, $`g \ge 0` on
$`|x| \ge 1`, and $`g > 0` on $`(0, 1/10]`. For $`R > 1` and $`0 < a \le \min\{R - 1, 1/10\}`,
put $`h_1(x) = g(x - a) + g(x + a) + (4 + 2\cos 2\pi ax)\,g(x)` and
$`h_2(x) = e^{-\pi x^2/4} - 2e^{-4\pi x^2}`. Then $`h = h_1 + g(a)h_2` has the properties of
Proposition 2.4 at the radius $`R`. -/
@[blueprint "prop:strict-sup.averaging" (autoDeps := true)]
theorem exists_strict_of_extremal {g : ℝ → ℝ} (hc : Continuous g) (he : ∀ x, g (-x) = g x)
    {C : ℝ} (hd : Decay g C) (hF : ∀ ξ, cosTransform g ξ = -g ξ) (h0 : g 0 = 0)
    (htail : ∀ x, 1 ≤ |x| → 0 ≤ g x) (hnear : ∀ x, 0 < x → x ≤ 1 / 10 → 0 < g x)
    {R : ℝ} (hR : 1 < R) :
    ∃ h : ℝ → ℝ, Strict (-1) R h := by
  obtain ⟨a, ha0, ha1, haR⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 10 ∧ 1 + a ≤ R :=
    ⟨min (1 / 10) ((R - 1) / 2), lt_min (by norm_num) (by linarith), min_le_left _ _,
      by linarith [min_le_right (1 / 10) ((R - 1) / 2)]⟩
  have hga : 0 < g a := hnear a ha0 ha1
  obtain ⟨h₁, hh₁c, hh₁e, ⟨C₁, hh₁d⟩, hh₁F, hh₁0, hh₁t⟩ := exists_averaged hc he hd hF h0 htail ha0
  obtain ⟨h₂, hh₂c, hh₂e, hh₂d, hh₂F, hh₂0, hh₂t⟩ := exists_gauss_minus
  have hfc : Continuous (h₁ + g a • h₂) := by fun_prop
  have hfe : ∀ x, (h₁ + g a • h₂) (-x) = (h₁ + g a • h₂) x := fun x ↦ by simp [hh₁e, hh₂e]
  have hfd : Decay (h₁ + g a • h₂) (C₁ + g a * 4) := fun x ↦
    calc |h₁ x + g a * h₂ x| ≤ |h₁ x| + g a * |h₂ x| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hga])
      _ ≤ C₁ / (1 + x ^ 2) + g a * (4 / (1 + x ^ 2)) :=
          add_le_add (hh₁d x) (mul_le_mul_of_nonneg_left (hh₂d x) hga.le)
      _ = (C₁ + g a * 4) / (1 + x ^ 2) := by ring
  refine ⟨h₁ + g a • h₂, ⟨hfe, hfc, ⟨_, hfd⟩, fun ξ ↦ ?_, ?_, fun x hx ↦ ?_⟩⟩
  · rw [fourierC_eq_cosTransform hfe (integrable_of_decay' hfc hfd),
      cosTransform_add_mul (integrable_of_decay' hh₁c hh₁d) (integrable_of_decay' hh₂c hh₂d),
      hh₁F, hh₂F]
    push_cast [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hh₁0, hh₂0]
    linarith
  · exact add_pos_of_nonneg_of_pos (hh₁t x (haR.trans hx)) (mul_pos hga (hh₂t x (by linarith)))

end SignUncertainty
