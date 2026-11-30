import ForMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import OptimalFunctions.SignUncertainty.LowerBound.WeakFourier
/-!
# The second-moment lemma

Lemma 1 of the regularity paper (`s = +1`, `d = 1`): if `f ∈ 𝒜₊(1)` satisfies `f̂ = f`, `f(0) = 0`,
and `f ≥ 0` just to the right of `0`, then `y² f(y)` is integrable and `∫ y² f(y) dy ≤ 0`. Since
`f(x) = ∫ f(y) cos(2πxy) dy` and `∫ f = f(0) = 0`,
`0 ≥ (f(0) - f(x))/x² = ∫ f(y) (1 - cos(2πxy))/x² dy` for small `x > 0`; the kernel tends to
`2π²y²`, and Fatou's lemma on the region where `f ≥ 0` gives both claims.

In the formalization the kernel is normalized as `k_t(y) = y² sinc(πyt)²`, which equals
`(1 - cos(2πyt))/(2π²t²)` for `t ≠ 0`, satisfies `0 ≤ k_t(y) ≤ y²`, and is continuous in `t`
with `k_0(y) = y²`. Fatou's lemma is applied along `t → 0⁺` to the positive parts of
`f k_t`, whose integrals are bounded by the integral of the negative part of `y² f(y)`; the
latter is finite because `f < 0` only on `|y| < r`.
-/

open MeasureTheory Real
open Informal
open Filter Topology
open scoped FourierTransform

namespace Research.SignUncertainty

/-! ### The kernel `y² sinc(πyt)²` -/

/-- The kernel `k_t(y) = y² sinc(πyt)²`. For `t ≠ 0` it equals `(1 - cos(2πyt))/(2π²t²)`
(`one_sub_cos_eq_momentKernel`), and `k_0(y) = y²`. -/
private noncomputable def momentKernel (t y : ℝ) : ℝ :=
  y ^ 2 * Real.sinc (π * y * t) ^ 2

private lemma momentKernel_nonneg (t y : ℝ) : 0 ≤ momentKernel t y :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma momentKernel_le (t y : ℝ) : momentKernel t y ≤ y ^ 2 :=
  mul_le_of_le_one_right (sq_nonneg y) (Real.sinc_sq_le_one _)

/-- `1 - cos(2πyt) = 2π²t² k_t(y)`, from `1 - cos 2u = 2 sin² u` and `sin u = u sinc u`. -/
private lemma one_sub_cos_eq_momentKernel (t y : ℝ) :
    1 - Real.cos (2 * π * y * t) = 2 * π ^ 2 * t ^ 2 * momentKernel t y := by
  rw [momentKernel, show 2 * π * y * t = 2 * (π * y * t) by ring, Real.cos_two_mul_eq_one_sub,
    Real.sin_eq_mul_sinc]
  ring

private lemma continuous_momentKernel_left (y : ℝ) : Continuous fun t => momentKernel t y := by
  unfold momentKernel; fun_prop

private lemma continuous_momentKernel_right (t : ℝ) : Continuous fun y => momentKernel t y := by
  unfold momentKernel; fun_prop

/-- The kernel tends to `y²` as `t → 0`. -/
private lemma tendsto_momentKernel (y : ℝ) :
    Tendsto (fun t => momentKernel t y) (𝓝 0) (𝓝 (y ^ 2)) := by
  simpa [momentKernel] using (continuous_momentKernel_left y).tendsto 0

/-! ### Consequences of `f̂ = f` -/

/-- `f̂ = f` in cosine form: `f(x) = ∫ f(y) cos(2πyx) dy`. -/
private lemma eq_integral_mul_cos {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ) (x : ℝ) :
    f x = ∫ y, f y * Real.cos (2 * π * y * x) :=
  Complex.ofReal_injective <| (hff x).symm.trans (fourierC_eq_cosTransform hf.even hf.integrable x)

private lemma integrable_mul_cos {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable fun y => f y * Real.cos (2 * π * y * x) :=
  hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)

/-- For `t > 0` with `f(t) ≥ 0`: `∫ f(y) k_t(y) dy = -f(t)/(2π²t²) ≤ 0`, using
`f(t) = ∫ f(y) cos(2πyt) dy` and `∫ f = f(0) = 0`. -/
private lemma integral_mul_momentKernel_nonpos {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) {t : ℝ} (ht : 0 < t)
    (hft : 0 ≤ f t) :
    Integrable (fun y => f y * momentKernel t y) ∧ ∫ y, f y * momentKernel t y ≤ 0 := by
  have hc : 0 < 2 * π ^ 2 * t ^ 2 := by positivity
  have heq : (fun y => f y * momentKernel t y) =
      fun y => (f y - f y * Real.cos (2 * π * y * t)) / (2 * π ^ 2 * t ^ 2) := by
    funext y
    rw [eq_div_iff hc.ne', ← mul_one_sub, one_sub_cos_eq_momentKernel]
    ring
  have hint0 : ∫ y, f y = 0 := by simpa [h0] using (eq_integral_mul_cos hf hff 0).symm
  have hcos := integrable_mul_cos hf.integrable t
  rw [heq]
  refine ⟨(hf.integrable.sub hcos).div_const _, ?_⟩
  rw [integral_div, integral_sub hf.integrable hcos, hint0, ← eq_integral_mul_cos hf hff t]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hft) hc.le

private lemma moment_nonpos_aux {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) {t : ℝ} (ht : 0 < t)
    (hft : 0 ≤ f t) :
    ∫⁻ y, ENNReal.ofReal (f y * momentKernel t y) ≤ ∫⁻ y, ENNReal.ofReal (-(y ^ 2 * f y)) := by
  obtain ⟨hint, hle⟩ := integral_mul_momentKernel_nonpos hf hff h0 ht hft
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, sub_nonpos] at hle
  have hint' : Integrable (fun y => -(f y * momentKernel t y)) := hint.neg
  refine ((ENNReal.toReal_le_toReal hint.lintegral_lt_top.ne hint'.lintegral_lt_top.ne).1
    hle).trans <| lintegral_mono fun y => ENNReal.ofReal_le_ofReal_iff'.2 ?_
  rcases le_or_gt 0 (f y) with hfy | hfy
  · exact .inr (neg_nonpos.2 (mul_nonneg hfy (momentKernel_nonneg t y)))
  · exact .inl (by linarith [mul_le_mul_of_nonpos_left (momentKernel_le t y) hfy.le])

set_option doc.verso true in
/-- *Lemma 1* of the regularity paper, for $`s = +1` and $`d = 1`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.moment" (autoDeps := true)]
theorem moment_nonpos {f : ℝ → ℝ} (hf : Admissible 1 f) (hff : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = f ξ)
    (h0 : f 0 = 0) {r : ℝ} (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ x : ℝ, 0 < x → x < ε → 0 ≤ f x) :
    Integrable (fun y : ℝ => y ^ 2 * f y) ∧ ∫ y, y ^ 2 * f y ≤ 0 := by
  have hfc := hf.continuous
  have hneg_le : ∀ y, -(y ^ 2 * f y) ≤ r ^ 2 * |f y| := fun y => by
    rcases lt_or_ge |y| r with hy | hy
    · nlinarith [sq_le_sq.2 (hy.le.trans (le_abs_self r)), neg_abs_le (f y), abs_nonneg (f y)]
    · nlinarith [mul_nonneg (sq_nonneg y) (htail y hy), abs_nonneg (f y)]
  have hB : ∫⁻ y, ENNReal.ofReal (-(y ^ 2 * f y)) < ⊤ :=
    (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hneg_le y)).trans_lt
      (hf.integrable.abs.const_mul (r ^ 2)).lintegral_lt_top
  have hlim : ∀ y, liminf (fun t => ENNReal.ofReal (f y * momentKernel t y)) (𝓝[>] 0) =
      ENNReal.ofReal (y ^ 2 * f y) := fun y =>
    Tendsto.liminf_eq <| ENNReal.tendsto_ofReal <| mul_comm (y ^ 2) (f y) ▸
      ((tendsto_momentKernel y).mono_left nhdsWithin_le_nhds).const_mul (f y)
  have hA : ∫⁻ y, ENNReal.ofReal (y ^ 2 * f y) ≤ ∫⁻ y, ENNReal.ofReal (-(y ^ 2 * f y)) :=
    (lintegral_congr hlim).symm.trans_le <| (lintegral_liminf_le fun t =>
      (hfc.mul (continuous_momentKernel_right t)).measurable.ennreal_ofReal).trans <|
        liminf_le_of_frequently_le' (eventually_of_mem (Ioo_mem_nhdsGT hε) fun t ht =>
          moment_nonpos_aux hf hff h0 ht.1 (hpos t ht.1 ht.2)).frequently
  have hint : Integrable (fun y : ℝ => y ^ 2 * f y) := by
    refine ⟨by fun_prop, hasFiniteIntegral_iff_enorm.2 <| (lintegral_mono fun y => ?_).trans_lt <|
      (lintegral_add_left (by fun_prop) _).trans_lt (ENNReal.add_lt_top.2 ⟨hA.trans_lt hB, hB⟩)⟩
    rw [Real.enorm_eq_ofReal_abs, abs_eq_max_neg, ENNReal.ofReal_max]
    exact max_le le_self_add le_add_self
  exact ⟨hint, (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint).trans_le
    (sub_nonpos.2 (ENNReal.toReal_mono hB.ne hA))⟩

end Research.SignUncertainty
