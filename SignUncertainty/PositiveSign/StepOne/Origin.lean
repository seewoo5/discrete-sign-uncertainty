import SignUncertainty.PositiveSign.StepOne.Bathtub
import SignUncertainty.PositiveSign.StepOne.Moment
import SignUncertainty.PositiveSign.StepOne.Window
/-!
# Negativity near the origin

Step 1 of §2.1 of Gonçalves–Oliveira e Silva–Ramos 2021. Let `f ∈ 𝒜₊(1)` be self-dual with
`f(0) = 0`, `‖f‖₁ = 1`, and `f ≥ 0` on `|x| ≥ r` with `r ≤ 0.595`. Then `f` takes negative values
arbitrarily close to `0⁺`.

Suppose instead that `f ≥ 0` on some `(0, ε)`. The second-moment lemma (`moment_nonpos`) gives
`∫ y² f ≤ 0`. Since `|f| ≤ 1` and `∫_0^r f₋ = 1/4`, the bathtub inequalities turn this into
`(r + 1/4) σ (r + 1/4 - σ) ≥ r/8` with `σ = ∫_0^r f₊`, and imply `r ≥ 1/4`. On the other hand
`f₊ ≤ B` on `[0, r]`, with `B(x) = 2 ∫_{r-1/4}^r (1 - cos 2πxy) dy`, and a bathtub estimate gives
`σ ≤ ∫_{1/4}^r B ≤ 0.121` (`window_integral_le`). These bounds are incompatible for
`1/4 ≤ r ≤ 0.595`. In Gonçalves–Oliveira e Silva–Ramos 2021 these steps are (2.2)–(2.6), Lemma 2,
(2.8) and (2.9).

Step 1 of Gonçalves–Oliveira e Silva–Ramos 2021 is stated for a minimizer and concludes that
`f < 0` on a punctured neighbourhood of `0`. Its proof uses minimality only through the bound
`r ≤ 0.595` (Theorem 2 of Gonçalves–Oliveira e Silva–Steinerberger 2017), so the statement here
is made for any such `f`. Its conclusion is weaker, as `moment_nonpos` assumes `f ≥ 0` on an
interval `(0, ε)` rather than along a sequence tending to `0`; this is the form used afterwards.

In the formalization the superlevel estimate (2.8) of Gonçalves–Oliveira e Silva–Ramos 2021
enters through the weight `1 - f₋` in place of the indicator of `{x ∈ [0, r] : f(x) ≥ 0}`: it
takes values in `[0, 1]`, equals `1` where `f ≥ 0`, and has mass exactly `r - 1/4` on `[0, r]`.
Then `f₊ ≤ (1 - f₋) B` on `[0, r]`, and the bathtub estimate for this weight gives
`σ ≤ ∫_{1/4}^r B` directly.

## References

* F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos, *On regularity and mass concentration
  phenomena for the sign uncertainty principle*, J. Geom. Anal. 31 (2021), arXiv:2003.10765v2.
* F. Gonçalves, D. Oliveira e Silva, S. Steinerberger, *Hermite polynomials, linear flows on the
  torus, and an uncertainty principle for roots*, J. Math. Anal. Appl. 451 (2017).
-/

open MeasureTheory Real Set
open Informal
open scoped FourierTransform

namespace SignUncertainty

/-! ### Consequences of `f̂ = f` -/

/-- For an even integrable `g` and any `r`, `∫ g = 2 (∫_0^r g + ∫_r^∞ g)`. -/
private lemma integral_eq_two_mul_of_even {g : ℝ → ℝ} (hg : ∀ x, g (-x) = g x)
    (hi : Integrable g) (r : ℝ) :
    ∫ x, g x = 2 * ((∫ x in (0 : ℝ)..r, g x) + ∫ x in Ioi r, g x) := by
  rw [intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn,
    ← integral_comp_abs]
  congr 1 with x
  rcases abs_choice x with h | h <;> simp [h, hg]

/-- `f̂ = f` in cosine form: `f(x) = ∫ f(y) cos(2πxy) dy`. -/
private lemma eq_integral_mul_cos {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ) (x : ℝ) :
    f x = ∫ y, f y * cos (2 * π * x * y) := by
  simpa [cosTransform, mul_right_comm _ x] using
    (hff x).symm.trans (fourierC_eq_cosTransform hf.even hf.integrable x)

/-- `∫ f = f(0) = 0`. -/
private lemma integral_eq_zero {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) : ∫ y, f y = 0 := by
  simpa [h0] using (eq_integral_mul_cos hf hff 0).symm

/-- `f(x) = ∫ -f(y) (1 - cos 2πxy) dy`, by `f̂ = f` and `∫ f = 0`. -/
private lemma eq_integral_neg_mul_one_sub_cos {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) (x : ℝ) :
    f x = ∫ y, -f y * (1 - cos (2 * π * x * y)) := by
  have hcos : Integrable fun y ↦ f y * cos (2 * π * x * y) :=
    hf.integrable.mul_bdd (c := 1) (by fun_prop)
      (ae_of_all _ fun y ↦ by simpa using abs_cos_le_one _)
  simp_rw [neg_mul, mul_one_sub, neg_sub]
  rw [integral_sub hcos hf.integrable, integral_eq_zero hf hff h0, sub_zero,
    ← eq_integral_mul_cos hf hff x]

/-! ### The mass of `f₋` -/

/-- `∫_0^r f₋ = 1/4`: the negative part has total mass `1/2`, is even, and vanishes on
`|x| ≥ r`. -/
private lemma integral_negPart_eq_one_div_four {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) (hnorm : ∫ x, |f x| = 1) {r : ℝ}
    (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) :
    ∫ x in (0 : ℝ)..r, max (-f x) 0 = 1 / 4 := by
  have htot : ∫ x, max (-f x) 0 = 1 / 2 := by
    have hpt : (fun x ↦ max (-f x) 0) = fun x ↦ (|f x| - f x) / 2 := funext fun x ↦ by
      linarith [max_zero_add_max_neg_zero_eq_abs_self (f x), max_zero_sub_eq_self (f x)]
    rw [hpt, integral_div, integral_sub hf.integrable.abs hf.integrable, hnorm,
      integral_eq_zero hf hff h0]
    norm_num
  have hzero : ∫ x in Ioi r, max (-f x) 0 = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
    max_eq_right (neg_nonpos.2 (htail x (hx.le.trans (le_abs_self x))))
  linarith [integral_eq_two_mul_of_even (g := fun x ↦ max (-f x) 0)
    (fun x ↦ by simp only [hf.even]) hf.integrable.neg.pos_part r]

/-- `r ≥ 1/4`, since `0 ≤ f₋ ≤ 1` has mass `1/4` on `[0, r]`. -/
private lemma one_div_four_le {f : ℝ → ℝ} (hf : Admissible 1 f) {r : ℝ}
    (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) (h1 : ∀ x, |f x| ≤ 1)
    (hm : ∫ x in (0 : ℝ)..r, max (-f x) 0 = 1 / 4) : 1 / 4 ≤ r := by
  have hr0 : 0 < r := by
    by_contra! h
    simp [fun x ↦ max_eq_right (neg_nonpos.2 (htail x (h.trans (abs_nonneg x))))] at hm
  simpa [hm] using intervalIntegral.integral_mono_on hr0.le
    ((hf.continuous.neg.max continuous_const).intervalIntegrable (μ := volume) 0 r)
    intervalIntegrable_const fun x _ ↦ max_le ((neg_le_abs _).trans (h1 x)) zero_le_one

/-! ### The moment inequality: (2.6) of Gonçalves–Oliveira e Silva–Ramos 2021 -/

/-- (2.6) of Gonçalves–Oliveira e Silva–Ramos 2021: with `σ = ∫_0^r f₊`,
`r/8 ≤ (r + 1/4) σ (r + 1/4 - σ)`. Split `∫_0^∞ y² f ≤ 0` as `∫_0^r y² f₊ - ∫_0^r y² f₋ +
∫_r^∞ y² f` and bound the three terms by the bathtub inequalities, using the masses `σ`, `1/4`
and `1/4 - σ`. -/
private lemma div_eight_le_mul_mul_sub {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) {r : ℝ} (hr0 : 0 ≤ r)
    (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) (h1 : ∀ x, |f x| ≤ 1)
    (hm : ∫ x in (0 : ℝ)..r, max (-f x) 0 = 1 / 4) {σ : ℝ}
    (hσ : ∫ x in (0 : ℝ)..r, max (f x) 0 = σ)
    (hmi : Integrable fun y : ℝ ↦ y ^ 2 * f y) (hmle : ∫ y, y ^ 2 * f y ≤ 0) :
    r / 8 ≤ (r + 1 / 4) * σ * (r + 1 / 4 - σ) := by
  have hpc : Continuous fun x ↦ max (f x) 0 := hf.continuous.max continuous_const
  have hnc : Continuous fun x ↦ max (-f x) 0 := hf.continuous.neg.max continuous_const
  have hf1 (x : ℝ) : f x ≤ 1 := (le_abs_self _).trans (h1 x)
  have hmass : ∫ x in Ioi r, f x = 1 / 4 - σ := by
    have : ∫ x in (0 : ℝ)..r, f x = σ - 1 / 4 := by
      rw [← hσ, ← hm, ← intervalIntegral.integral_sub (hpc.intervalIntegrable _ _)
        (hnc.intervalIntegrable _ _)]
      simp only [max_zero_sub_eq_self]
    linarith [integral_eq_two_mul_of_even hf.even hf.integrable r, integral_eq_zero hf hff h0]
  have hlow := bathtub_lower hr0 (h := fun x ↦ max (f x) 0) (w := (· ^ 2))
    (fun x _ ↦ le_max_right _ _) (fun x _ ↦ max_le (hf1 x) zero_le_one)
    (hpc.intervalIntegrable _ _) hσ (pow_left_monotoneOn.mono fun x hx ↦ hx.1)
  have hup := bathtub_upper hr0 (h := fun x ↦ max (-f x) 0) (w := (· ^ 2))
    (fun x _ ↦ le_max_right _ _) (fun x _ ↦ max_le ((neg_le_abs _).trans (h1 x)) zero_le_one)
    (hnc.intervalIntegrable _ _) hm (pow_left_monotoneOn.mono fun x hx ↦ hx.1)
  have hIoi := bathtub_lower_Ioi (h := f) (w := (· ^ 2))
    (fun x hx ↦ htail x (hx.le.trans (le_abs_self x))) (fun x _ ↦ hf1 x)
    hf.integrable.integrableOn hmass (pow_left_monotoneOn.mono fun x hx ↦ hr0.trans hx)
    (by simpa only [mul_comm] using hmi.integrableOn)
  have hparts := intervalIntegral.integral_sub
    ((hpc.mul (continuous_pow 2)).intervalIntegrable (μ := volume) 0 r)
    ((hnc.mul (continuous_pow 2)).intervalIntegrable 0 r)
  simp only [Pi.mul_apply, ← sub_mul, max_zero_sub_eq_self, mul_comm (f _),
    integral_pow] at hparts hlow hup hIoi
  linarith [integral_eq_two_mul_of_even (g := fun y ↦ y ^ 2 * f y)
    (fun y ↦ by simp only [neg_sq, hf.even]) hmi r]

/-! ### Lemma 2 and the bound (2.9) of Gonçalves–Oliveira e Silva–Ramos 2021 -/

/-- For `0 ≤ x ≤ r ≤ 119/200`, `y ↦ 1 - cos(2πxy)` is increasing on `[0, r]`, since there
`2πxy ≤ π`. -/
private lemma monotoneOn_one_sub_cos {r x : ℝ} (hr : r ≤ 119 / 200) (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    MonotoneOn (fun y ↦ 1 - cos (2 * π * x * y)) (Icc 0 r) := by
  intro a ha b hb hab
  have hxb : x * b ≤ 1 / 2 := by nlinarith [mul_le_mul hxr hb.2 hb.1 (hx0.trans hxr)]
  have hx : 0 ≤ 2 * π * x := by positivity
  exact sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hx ha.1)
    (by nlinarith [pi_pos]) (by gcongr)) 1

/-- *Lemma 2 of Gonçalves–Oliveira e Silva–Ramos 2021*, as `f(x) ≤ B(x)` for `0 ≤ x ≤ r`, with
`B(x) = 2 ∫_{r-1/4}^r (1 - cos 2πxy) dy`: `f(x) = ∫ -f(y) (1 - cos 2πxy) dy` is at most
`2 ∫_0^r f₋(y) (1 - cos 2πxy) dy`, and the bathtub estimate for the increasing weight
`y ↦ 1 - cos 2πxy` on `[0, r]` bounds this by `B(x)`. -/
private lemma le_two_mul_integral_one_sub_cos {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 119 / 200) (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) (h1 : ∀ x, |f x| ≤ 1)
    (hm : ∫ x in (0 : ℝ)..r, max (-f x) 0 = 1 / 4) {x : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    f x ≤ 2 * ∫ y in (r - 1 / 4)..r, (1 - cos (2 * π * x * y)) := by
  have hKc : Continuous fun y : ℝ ↦ 1 - cos (2 * π * x * y) := by fun_prop
  have hKb (y : ℝ) : ‖1 - cos (2 * π * x * y)‖ ≤ 2 :=
    abs_le.2 ⟨by linarith [cos_le_one (2 * π * x * y)],
      by linarith [neg_one_le_cos (2 * π * x * y)]⟩
  have hint_m : Integrable fun y ↦ max (-f y) 0 * (1 - cos (2 * π * x * y)) :=
    hf.integrable.neg.pos_part.mul_bdd hKc.aestronglyMeasurable (ae_of_all _ hKb)
  have hint_f : Integrable fun y ↦ -f y * (1 - cos (2 * π * x * y)) :=
    hf.integrable.neg.mul_bdd hKc.aestronglyMeasurable (ae_of_all _ hKb)
  have hz : ∫ y in Ioi r, max (-f y) 0 * (1 - cos (2 * π * x * y)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      rw [max_eq_right (neg_nonpos.2 (htail y (hy.le.trans (le_abs_self y)))), zero_mul]
  linarith [eq_integral_neg_mul_one_sub_cos hf hff h0 x, integral_mono hint_f hint_m fun y ↦
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 (cos_le_one _)),
    integral_eq_two_mul_of_even (g := fun y ↦ max (-f y) 0 * (1 - cos (2 * π * x * y)))
      (fun y ↦ by simp only [hf.even, mul_neg, cos_neg]) hint_m r,
    bathtub_upper hr0 (h := fun y ↦ max (-f y) 0) (w := fun y ↦ 1 - cos (2 * π * x * y))
      (fun y _ ↦ le_max_right _ _) (fun y _ ↦ max_le ((neg_le_abs _).trans (h1 y)) zero_le_one)
      ((hf.continuous.neg.max continuous_const).intervalIntegrable _ _) hm
      (monotoneOn_one_sub_cos hr hx0 hxr)]

/-- The weight `B(x) = 2 ∫_{r-1/4}^r (1 - cos 2πxy) dy` is increasing on `[0, r]`. -/
private lemma monotoneOn_two_mul_integral_one_sub_cos {r : ℝ} (hr1 : 1 / 4 ≤ r)
    (hr : r ≤ 119 / 200) :
    MonotoneOn (fun x ↦ 2 * ∫ y in (r - 1 / 4)..r, (1 - cos (2 * π * x * y))) (Icc 0 r) :=
  fun a ha b hb hab ↦ mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy ↦ by
      simpa only [mul_right_comm _ y] using
        monotoneOn_one_sub_cos hr (by linarith [hy.1]) hy.2 ha hb hab) zero_le_two

/-- (2.9) of Gonçalves–Oliveira e Silva–Ramos 2021: `σ = ∫_0^r f₊ ≤ ∫_{1/4}^r B ≤ 0.121`.
Pointwise `f₊ ≤ (1 - f₋) B` on `[0, r]` (`le_two_mul_integral_one_sub_cos` where `f ≥ 0`), and
`1 - f₋ ∈ [0, 1]` has mass `r - 1/4` there, so the bathtub estimate moves it to `[1/4, r]`. -/
private lemma integral_posPart_le {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) {r : ℝ} (hr1 : 1 / 4 ≤ r)
    (hr : r ≤ 119 / 200) (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) (h1 : ∀ x, |f x| ≤ 1)
    (hm : ∫ x in (0 : ℝ)..r, max (-f x) 0 = 1 / 4) :
    ∫ x in (0 : ℝ)..r, max (f x) 0 ≤ 121 / 1000 := by
  have hr0 : 0 ≤ r := by linarith
  have hfc := hf.continuous
  have hnc : Continuous fun x ↦ max (-f x) 0 := hfc.neg.max continuous_const
  have hfm1 (y : ℝ) : max (-f y) 0 ≤ 1 := max_le ((neg_le_abs _).trans (h1 y)) zero_le_one
  have hpt : ∀ x ∈ Icc 0 r, max (f x) 0 ≤
      (1 - max (-f x) 0) * (2 * ∫ y in (r - 1 / 4)..r, (1 - cos (2 * π * x * y))) := by
    intro x hx
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero, one_mul]
      exact le_two_mul_integral_one_sub_cos hf hff h0 hr0 hr htail h1 hm hx.1 hx.2
    · rw [max_eq_right h]
      exact mul_nonneg (sub_nonneg.2 (hfm1 x)) (mul_nonneg zero_le_two
        (intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ sub_nonneg.2 (cos_le_one _)))
  have hmass : ∫ x in (0 : ℝ)..r, (1 - max (-f x) 0) = r - 1 / 4 := by
    simp [intervalIntegral.integral_sub intervalIntegrable_const (hnc.intervalIntegrable _ _), hm]
  have hbt := bathtub_upper hr0 (h := fun x ↦ 1 - max (-f x) 0)
    (w := fun x ↦ 2 * ∫ y in (r - 1 / 4)..r, (1 - cos (2 * π * x * y)))
    (fun x _ ↦ sub_nonneg.2 (hfm1 x)) (fun x _ ↦ sub_le_self _ (le_max_right _ _))
    ((continuous_const.sub hnc).intervalIntegrable _ _) hmass
    (monotoneOn_two_mul_integral_one_sub_cos hr1 hr)
  rw [sub_sub_cancel] at hbt
  linarith [window_integral_le hr1 hr, intervalIntegral.integral_mono_on hr0
    ((hfc.max continuous_const).intervalIntegrable (μ := volume) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hpt]

/-! ### The contradiction -/

set_option doc.verso true in
/-- *Step 1 of §2.1 of Gonçalves–Oliveira e Silva–Ramos 2021*, for any $`f` as there with
$`r \le 0.595` in place of a minimizer, and with the weaker conclusion that $`f` is negative
somewhere in $`(0, \varepsilon)`, for every $`\varepsilon > 0`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.origin-negativity" (autoDeps := true)]
theorem exists_neg_near_origin {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) (hnorm : ∫ x, |f x| = 1) {r : ℝ}
    (hr : r ≤ 119 / 200) (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < ε ∧ f x < 0 := by
  by_contra! hpos
  obtain ⟨hmi, hmle⟩ := moment_nonpos hf hff h0 htail hε hpos
  have h1 (x : ℝ) : |f x| ≤ 1 := by
    rw [eq_integral_mul_cos hf hff x, ← hnorm, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hf.integrable.abs (ae_of_all _ fun y ↦ ?_)
    simp [mul_le_of_le_one_right, abs_cos_le_one]
  have hm := integral_negPart_eq_one_div_four hf hff h0 hnorm htail
  have hr1 := one_div_four_le hf htail h1 hm
  obtain ⟨σ, hσ⟩ : ∃ σ, ∫ x in (0 : ℝ)..r, max (f x) 0 = σ := ⟨_, rfl⟩
  have h26 := div_eight_le_mul_mul_sub hf hff h0 (by linarith) htail h1 hm hσ hmi hmle
  have h29 : σ ≤ 121 / 1000 := hσ ▸ integral_posPart_le hf hff h0 hr1 hr htail h1 hm
  -- With `a = r + 1/4`: `a σ (a - σ) ≤ 0.121 a (a - 0.121) < r/8` for `1/4 ≤ r ≤ 119/200`.
  have ha : 0 ≤ r + 1 / 4 - σ - 121 / 1000 := by linarith
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h29) ha) (by linarith : (0 : ℝ) ≤ r + 1 / 4),
    mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hr)]

end SignUncertainty
