import OptimalFunctions.SignUncertainty.PositiveSign.StepOne.Bathtub
import OptimalFunctions.SignUncertainty.PositiveSign.StepOne.Moment
import OptimalFunctions.SignUncertainty.PositiveSign.StepOne.Window
/-!
# Negativity near the origin

Step 1 of §2.1 of the regularity paper. Let `f ∈ 𝒜₊(1)` be self-dual with `f(0) = 0`,
`‖f‖₁ = 1`, and `f ≥ 0` on `|x| ≥ r` with `r ≤ 0.595`. Then `f` takes negative values arbitrarily
close to `0⁺`. Otherwise Lemma 1 (`moment_nonpos`) gives `∫ y² f ≤ 0`; the bathtub inequalities
turn this into `(r + 1/4) σ (r + 1/4 - σ) ≥ r/8` with `σ = ∫_0^r f₊` (2.6); Lemma 2 and the
superlevel estimate (2.8) give `σ ≤ Φ(r) ≤ 0.121` (2.9), and these are incompatible for
`1/4 ≤ r ≤ 0.595` (the paper's constants). The paper uses minimality only through the bound
on `r`, so the statement is made for any such `f`.

In the formalization the superlevel estimate enters through the weight `1 - f₋` in place of the
indicator of `{x ∈ [0, r] : f(x) ≥ 0}`: it takes values in `[0, 1]`, equals `1` where `f ≥ 0`,
and has mass exactly `r - 1/4` on `[0, r]`. Lemma 2 gives `f₊ ≤ (1 - f₋) B` on `[0, r]`, with
`B(x) = 2 ∫_{r-1/4}^r (1 - cos 2πxy) dy`, and the bathtub estimate for this weight gives
`σ ≤ ∫_{1/4}^r B = Φ(r)` directly.
-/

open MeasureTheory Real Set
open Informal
open scoped FourierTransform

namespace Research.SignUncertainty

/-! ### Even functions -/

/-- For an even integrable `g` and any `r`: `∫ g = 2 (∫_0^r g + ∫_r^∞ g)`. -/
private lemma origin_integral_even_split {g : ℝ → ℝ} (hg : ∀ x, g (-x) = g x)
    (hi : Integrable g) (r : ℝ) :
    ∫ x, g x = 2 * ((∫ x in (0 : ℝ)..r, g x) + ∫ x in Ioi r, g x) := by
  rw [intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn,
    ← integral_comp_abs]
  congr 1 with x
  rcases abs_choice x with h | h <;> simp [h, hg]

/-! ### Consequences of `f̂ = f` -/

/-- `f̂ = f` in cosine form: `f(x) = ∫ f(y) cos(2πxy) dy`. -/
private lemma origin_eq_integral_cos {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ) (x : ℝ) :
    f x = ∫ y, f y * Real.cos (2 * π * x * y) := by
  simpa [cosTransform, mul_right_comm _ x] using
    (hff x).symm.trans (fourierC_eq_cosTransform hf.even hf.integrable x)

/-- `y ↦ f(y) cos(2πxy)` is integrable for integrable `f`. -/
private lemma origin_integrable_mul_cos {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable fun y => f y * Real.cos (2 * π * x * y) :=
  hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)

/-- `∫ f = f(0) = 0`. -/
private lemma origin_integral_eq_zero {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) : ∫ y, f y = 0 := by
  simpa [h0] using (origin_eq_integral_cos hf hff 0).symm

/-- `|f(x)| ≤ ‖f‖₁ = 1`. -/
private lemma origin_abs_le_one {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ) (hnorm : ∫ x, |f x| = 1) (x : ℝ) : |f x| ≤ 1 := by
  rw [origin_eq_integral_cos hf hff x, ← hnorm, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hf.integrable.abs (ae_of_all _ fun y => ?_)
  simp [mul_le_of_le_one_right, Real.abs_cos_le_one]

/-! ### The masses of `f₊` and `f₋` -/

/-- `∫_0^r f₋ = 1/4`: the negative part has total mass `1/2`, is even, and vanishes on
`|x| ≥ r`. -/
private lemma origin_neg_part_mass {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) (hnorm : ∫ x, |f x| = 1) {r : ℝ}
    (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) :
    ∫ x in (0 : ℝ)..r, max (-f x) 0 = 1 / 4 := by
  have htot : ∫ x, max (-f x) 0 = 1 / 2 := by
    have hpt : (fun x => max (-f x) 0) = fun x => (|f x| - f x) / 2 := funext fun x => by
      linarith [max_zero_add_max_neg_zero_eq_abs_self (f x), max_zero_sub_eq_self (f x)]
    rw [hpt, integral_div, integral_sub hf.integrable.abs hf.integrable, hnorm,
      origin_integral_eq_zero hf hff h0]
    norm_num
  have hzero : ∫ x in Ioi r, max (-f x) 0 = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
    max_eq_right (neg_nonpos.2 (htail x (hx.le.trans (le_abs_self x))))
  linarith [origin_integral_even_split (g := fun x => max (-f x) 0)
    (fun x => by simp only [hf.even]) hf.integrable.neg.pos_part r]

/-- The cutoff satisfies `r ≥ 1/4`, since `0 ≤ f₋ ≤ 1` has mass `1/4` on `[0, r]`. -/
private lemma origin_quarter_le {f : ℝ → ℝ} (hf : Admissible 1 f) {r : ℝ}
    (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) (h1 : ∀ x, |f x| ≤ 1)
    (hm : ∫ x in (0 : ℝ)..r, max (-f x) 0 = 1 / 4) : 1 / 4 ≤ r := by
  have hr0 : 0 < r := by
    by_contra! h
    simp [fun x => max_eq_right (neg_nonpos.2 (htail x (h.trans (abs_nonneg x))))] at hm
  simpa [hm] using intervalIntegral.integral_mono_on hr0.le
    ((hf.continuous.neg.max continuous_const).intervalIntegrable (μ := volume) 0 r)
    intervalIntegrable_const fun x _ => max_le ((neg_le_abs _).trans (h1 x)) zero_le_one

/-! ### The moment inequality (2.6) -/

/-- The weight `y²` is increasing on any set of nonnegative reals. -/
private lemma origin_monotoneOn_sq {s : Set ℝ} (hs : ∀ x ∈ s, 0 ≤ x) :
    MonotoneOn (fun x : ℝ => x ^ 2) s :=
  fun a ha _ _ hab => pow_le_pow_left₀ (hs a ha) hab 2

/-- The second-moment inequality after the three bathtub estimates, for `σ = ∫_0^r f₊`:
`σ³ - (r³ - (r - 1/4)³) + ((r + (1/4 - σ))³ - r³) ≤ 0`. -/
private lemma origin_moment_ineq {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) {r : ℝ} (hr0 : 0 ≤ r)
    (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) (h1 : ∀ x, |f x| ≤ 1)
    (hm : ∫ x in (0 : ℝ)..r, max (-f x) 0 = 1 / 4) {σ : ℝ}
    (hσ : ∫ x in (0 : ℝ)..r, max (f x) 0 = σ)
    (hmi : Integrable fun y : ℝ => y ^ 2 * f y) (hmle : ∫ y, y ^ 2 * f y ≤ 0) :
    σ ^ 3 - (r ^ 3 - (r - 1 / 4) ^ 3) + ((r + (1 / 4 - σ)) ^ 3 - r ^ 3) ≤ 0 := by
  have hpc : Continuous fun x => max (f x) 0 := hf.continuous.max continuous_const
  have hnc : Continuous fun x => max (-f x) 0 := hf.continuous.neg.max continuous_const
  have hf1 : ∀ x, f x ≤ 1 := fun x => (le_abs_self _).trans (h1 x)
  have hfr : ∫ x in (0 : ℝ)..r, f x = σ - 1 / 4 := by
    rw [← hσ, ← hm, ← intervalIntegral.integral_sub (hpc.intervalIntegrable _ _)
      (hnc.intervalIntegrable _ _)]
    simp only [max_zero_sub_eq_self]
  have hmass : ∫ x in Ioi r, f x = 1 / 4 - σ := by
    linarith [origin_integral_even_split hf.even hf.integrable r, origin_integral_eq_zero hf hff h0]
  have hlow := bathtub_lower hr0 (h := fun x => max (f x) 0) (w := fun x => x ^ 2)
    (fun x _ => le_max_right _ _) (fun x _ => max_le (hf1 x) zero_le_one)
    (hpc.intervalIntegrable _ _) hσ (origin_monotoneOn_sq fun x hx => hx.1)
  have hup := bathtub_upper hr0 (h := fun x => max (-f x) 0) (w := fun x => x ^ 2)
    (fun x _ => le_max_right _ _) (fun x _ => max_le ((neg_le_abs _).trans (h1 x)) zero_le_one)
    (hnc.intervalIntegrable _ _) hm (origin_monotoneOn_sq fun x hx => hx.1)
  have hIoi := bathtub_lower_Ioi (h := f) (w := fun x => x ^ 2)
    (fun x hx => htail x (hx.le.trans (le_abs_self x))) (fun x _ => hf1 x)
    hf.integrable.integrableOn hmass (origin_monotoneOn_sq fun x hx => hr0.trans hx)
    (by simpa only [mul_comm] using hmi.integrableOn)
  have hparts := intervalIntegral.integral_sub
    ((hpc.mul (continuous_pow 2)).intervalIntegrable (μ := volume) 0 r)
    ((hnc.mul (continuous_pow 2)).intervalIntegrable 0 r)
  simp only [Pi.mul_apply, ← sub_mul, max_zero_sub_eq_self, mul_comm (f _),
    integral_pow] at hparts hlow hup hIoi
  linarith [origin_integral_even_split (g := fun y => y ^ 2 * f y)
    (fun y => by simp only [neg_sq, hf.even]) hmi r]

/-! ### Lemma 2 and the bound `σ ≤ 0.121` (2.9) -/

/-- `1 - cos(2πt)` is increasing on `[0, 1/2]`. -/
private lemma origin_one_sub_cos_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    1 - Real.cos (2 * π * s) ≤ 1 - Real.cos (2 * π * t) :=
  sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
    (by gcongr)) 1

/-- For `0 ≤ a, b ≤ r ≤ 119/200`: `a b ≤ 1/2`. -/
private lemma origin_mul_le_half {r a b : ℝ} (hr : r ≤ 119 / 200) (ha0 : 0 ≤ a) (har : a ≤ r)
    (hb0 : 0 ≤ b) (hbr : b ≤ r) : a * b ≤ 1 / 2 := by
  nlinarith [mul_le_mul har hbr hb0 (ha0.trans har)]

/-- The weight `B(x) = 2 ∫_{r-1/4}^r (1 - cos 2πxy) dy` of Lemma 2 is continuous. -/
private lemma origin_window_continuous (r : ℝ) :
    Continuous fun x : ℝ => 2 * ∫ y in (r - 1 / 4)..r, (1 - Real.cos (2 * π * x * y)) :=
  continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _)

/-- `B ≥ 0`. -/
private lemma origin_window_nonneg (r x : ℝ) :
    0 ≤ 2 * ∫ y in (r - 1 / 4)..r, (1 - Real.cos (2 * π * x * y)) :=
  mul_nonneg zero_le_two
    (intervalIntegral.integral_nonneg (by linarith) fun y _ => sub_nonneg.2 (Real.cos_le_one _))

/-- `B` is increasing on `[0, r]`: each `x ↦ 1 - cos(2πxy)`, `y ∈ [r - 1/4, r]`, is. -/
private lemma origin_window_monotoneOn {r : ℝ} (hr1 : 1 / 4 ≤ r) (hr : r ≤ 119 / 200) :
    MonotoneOn (fun x : ℝ => 2 * ∫ y in (r - 1 / 4)..r, (1 - Real.cos (2 * π * x * y)))
      (Icc 0 r) := by
  refine fun a ha b hb hab => mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on
    (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => ?_) zero_le_two
  have hy0 : 0 ≤ y := by linarith [hy.1]
  simpa only [mul_assoc] using origin_one_sub_cos_le (mul_nonneg ha.1 hy0)
    (mul_le_mul_of_nonneg_right hab hy0) (origin_mul_le_half hr hb.1 hb.2 hy0 hy.2)

/-- **Lemma 2** of the regularity paper: for `0 ≤ x ≤ r`,
`f(x) = -∫ f(y)(1 - cos 2πxy) dy ≤ 2 ∫_0^r f₋(y)(1 - cos 2πxy) dy ≤ B(x)`. -/
private lemma origin_le_window {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 119 / 200) (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) (h1 : ∀ x, |f x| ≤ 1)
    (hm : ∫ x in (0 : ℝ)..r, max (-f x) 0 = 1 / 4) {x : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    f x ≤ 2 * ∫ y in (r - 1 / 4)..r, (1 - Real.cos (2 * π * x * y)) := by
  have hKc : Continuous fun y : ℝ => 1 - Real.cos (2 * π * x * y) := by fun_prop
  have hKb : ∀ y : ℝ, ‖1 - Real.cos (2 * π * x * y)‖ ≤ 2 := fun y =>
    abs_le.2 ⟨by linarith [Real.cos_le_one (2 * π * x * y)],
      by linarith [Real.neg_one_le_cos (2 * π * x * y)]⟩
  have hrepr : f x = ∫ y, -f y * (1 - Real.cos (2 * π * x * y)) := by
    simp_rw [neg_mul, mul_one_sub, neg_sub]
    rw [integral_sub (origin_integrable_mul_cos hf.integrable x) hf.integrable,
      origin_integral_eq_zero hf hff h0, sub_zero, ← origin_eq_integral_cos hf hff x]
  have hint_m : Integrable fun y => max (-f y) 0 * (1 - Real.cos (2 * π * x * y)) :=
    hf.integrable.neg.pos_part.mul_bdd hKc.aestronglyMeasurable (ae_of_all _ hKb)
  have hint_f : Integrable fun y => -f y * (1 - Real.cos (2 * π * x * y)) :=
    hf.integrable.neg.mul_bdd hKc.aestronglyMeasurable (ae_of_all _ hKb)
  have hz : ∫ y in Ioi r, max (-f y) 0 * (1 - Real.cos (2 * π * x * y)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
      rw [max_eq_right (neg_nonpos.2 (htail y (hy.le.trans (le_abs_self y)))), zero_mul]
  have hmono : MonotoneOn (fun y : ℝ => 1 - Real.cos (2 * π * x * y)) (Icc 0 r) :=
    fun a ha b hb hab => by
      simpa only [mul_assoc] using origin_one_sub_cos_le (mul_nonneg hx0 ha.1)
        (mul_le_mul_of_nonneg_left hab hx0) (origin_mul_le_half hr hx0 hxr hb.1 hb.2)
  linarith [integral_mono hint_f hint_m fun y =>
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 (Real.cos_le_one _)),
    origin_integral_even_split (g := fun y => max (-f y) 0 * (1 - Real.cos (2 * π * x * y)))
      (fun y => by simp only [hf.even, mul_neg, Real.cos_neg]) hint_m r,
    bathtub_upper hr0 (h := fun y => max (-f y) 0) (w := fun y => 1 - Real.cos (2 * π * x * y))
      (fun y _ => le_max_right _ _) (fun y _ => max_le ((neg_le_abs _).trans (h1 y)) zero_le_one)
      ((hf.continuous.neg.max continuous_const).intervalIntegrable _ _) hm hmono]

/-- (2.9): `σ = ∫_0^r f₊ ≤ ∫_{1/4}^r B ≤ 0.121`. Pointwise `f₊ ≤ (1 - f₋) B` on `[0, r]` (Lemma 2
where `f ≥ 0`), and `1 - f₋ ∈ [0, 1]` has mass `r - 1/4` there, so the bathtub estimate
moves it to `[1/4, r]`. -/
private lemma origin_pos_part_le {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) {r : ℝ} (hr1 : 1 / 4 ≤ r)
    (hr : r ≤ 119 / 200) (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) (h1 : ∀ x, |f x| ≤ 1)
    (hm : ∫ x in (0 : ℝ)..r, max (-f x) 0 = 1 / 4) :
    ∫ x in (0 : ℝ)..r, max (f x) 0 ≤ 121 / 1000 := by
  have hr0 : 0 ≤ r := by linarith
  have hnc : Continuous fun x => max (-f x) 0 := hf.continuous.neg.max continuous_const
  have hfm1 : ∀ y, -f y ≤ 1 := fun y => (neg_le_abs _).trans (h1 y)
  have hBc := origin_window_continuous r
  have hpt : ∀ x ∈ Icc 0 r, max (f x) 0 ≤
      (1 - max (-f x) 0) * (2 * ∫ y in (r - 1 / 4)..r, (1 - Real.cos (2 * π * x * y))) := by
    intro x hx
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero, one_mul]
      exact origin_le_window hf hff h0 hr0 hr htail h1 hm hx.1 hx.2
    · rw [max_eq_right h]
      exact mul_nonneg (sub_nonneg.2 (max_le (hfm1 x) zero_le_one)) (origin_window_nonneg r x)
  have hmass : ∫ x in (0 : ℝ)..r, (1 - max (-f x) 0) = r - 1 / 4 := by
    simp [intervalIntegral.integral_sub intervalIntegrable_const (hnc.intervalIntegrable _ _), hm]
  have hbt := bathtub_upper hr0 (h := fun x => 1 - max (-f x) 0)
    (w := fun x => 2 * ∫ y in (r - 1 / 4)..r, (1 - Real.cos (2 * π * x * y)))
    (fun x _ => sub_nonneg.2 (max_le (hfm1 x) zero_le_one))
    (fun x _ => sub_le_self _ (le_max_right _ _))
    ((continuous_const.sub hnc).intervalIntegrable _ _) hmass (origin_window_monotoneOn hr1 hr)
  rw [sub_sub_cancel] at hbt
  linarith [window_integral_le hr1 hr, intervalIntegral.integral_mono_on hr0
    ((hf.continuous.max continuous_const).intervalIntegrable (μ := volume) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hpt]

/-! ### The contradiction -/

/-- (2.6) and (2.9) are incompatible for `1/4 ≤ r ≤ 119/200`. With `a = r + 1/4`, the moment
inequality reads `a σ (a - σ) ≥ r/8`; for `σ ≤ 0.121 < a/2` the left side is at most
`0.121 a (a - 0.121)`, and `0.121 a (a - 0.121) < r/8` on `[1/4, 119/200]`. -/
private lemma origin_arith {r σ : ℝ} (hr1 : 1 / 4 ≤ r) (hr : r ≤ 119 / 200) (hσ : σ ≤ 121 / 1000)
    (h : σ ^ 3 - (r ^ 3 - (r - 1 / 4) ^ 3) + ((r + (1 / 4 - σ)) ^ 3 - r ^ 3) ≤ 0) : False := by
  have ha : (0 : ℝ) ≤ r + 1 / 4 := by linarith
  have hb : (0 : ℝ) ≤ r + 1 / 4 - σ - 121 / 1000 := by linarith
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hσ) hb) ha,
    mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hr)]

set_option doc.verso true in
/-- *Step 1* of the regularity paper: $`f` is negative somewhere in $`(0, \varepsilon)`, for every
$`\varepsilon > 0`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.origin-negativity" (autoDeps := true)]
theorem exists_neg_near_origin {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) (hnorm : ∫ x, |f x| = 1) {r : ℝ}
    (hr : r ≤ 119 / 200) (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < ε ∧ f x < 0 := by
  by_contra! hpos
  obtain ⟨hmi, hmle⟩ := moment_nonpos hf hff h0 htail hε hpos
  have h1 := origin_abs_le_one hf hff hnorm
  have hm := origin_neg_part_mass hf hff h0 hnorm htail
  have hr1 := origin_quarter_le hf htail h1 hm
  exact origin_arith hr1 hr (origin_pos_part_le hf hff h0 hr1 hr htail h1 hm)
    (origin_moment_ineq hf hff h0 (by linarith) htail h1 hm rfl hmi hmle)

end Research.SignUncertainty
