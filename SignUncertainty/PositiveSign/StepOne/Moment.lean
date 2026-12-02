import ForMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import SignUncertainty.LowerBound.WeakFourier
/-!
# The second-moment lemma

Lemma 1 of Gonçalves–Oliveira e Silva–Ramos 2021, for `s = +1` and `d = 1`: if `f ∈ 𝒜₊(1)`
satisfies `f̂ = f`, `f(0) = 0`, and `f ≥ 0` just to the right of `0`, then `y² f(y)` is integrable
and `∫ y² f(y) dy ≤ 0`. Since `f(x) = ∫ f(y) cos(2πxy) dy` and `∫ f = f(0) = 0`,
`0 ≥ (f(0) - f(x))/x² = ∫ f(y) (1 - cos(2πxy))/x² dy` for small `x > 0` with `f(x) ≥ 0`, and the
kernel tends to `2π²y²`.

That paper (§5) splits the last integral at `|y| = r(f)` and uses dominated convergence inside
and Fatou's lemma outside. Here the kernel is normalized as `k_t(y) = y² sinc(πyt)²`, which equals
`(1 - cos(2πyt))/(2π²t²)` for `t ≠ 0`, satisfies `0 ≤ k_t(y) ≤ y²`, and is continuous in `t`
with `k_0(y) = y²`. Fatou's lemma is applied along `t → 0⁺` to the positive parts of `f k_t`,
whose integrals are bounded by the integral of the negative part of `y² f(y)`; the latter is
finite because `f < 0` only on `|y| < r`.

## Reference

* F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos, *On regularity and mass concentration
  phenomena for the sign uncertainty principle*, J. Geom. Anal. 31 (2021), arXiv:2003.10765v2.
-/

open MeasureTheory Real
open Informal
open Filter Topology
open scoped FourierTransform

namespace SignUncertainty

/-- The kernel `k_t(y) = y² sinc(πyt)²`, equal to `(1 - cos(2πyt))/(2π²t²)` for `t ≠ 0`. -/
private noncomputable def momentKernel (t y : ℝ) : ℝ :=
  y ^ 2 * sinc (π * y * t) ^ 2

/-! ### Consequences of `f̂ = f` -/

/-- `f̂ = f` in cosine form: `f(x) = ∫ f(y) cos(2πyx) dy`. -/
private lemma eq_integral_mul_cos {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ) (x : ℝ) :
    f x = ∫ y, f y * cos (2 * π * y * x) :=
  Complex.ofReal_injective <| (hff x).symm.trans (fourierC_eq_cosTransform hf.even hf.integrable x)

/-- `y ↦ f(y) cos(2πyx)` is integrable for integrable `f`. -/
private lemma integrable_mul_cos {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable fun y ↦ f y * cos (2 * π * y * x) :=
  hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun y ↦ by simpa using abs_cos_le_one _)

/-- For `t > 0` with `f(t) ≥ 0`, `f k_t` is integrable and `∫ f k_t = -f(t)/(2π²t²) ≤ 0`, since
`f(t) = ∫ f(y) cos(2πyt) dy` and `∫ f = f(0) = 0`. -/
private lemma integral_mul_momentKernel_nonpos {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) {t : ℝ} (ht : 0 < t)
    (hft : 0 ≤ f t) :
    Integrable (fun y ↦ f y * momentKernel t y) ∧ ∫ y, f y * momentKernel t y ≤ 0 := by
  have hc : 0 < 2 * π ^ 2 * t ^ 2 := by positivity
  have heq : (fun y ↦ f y * momentKernel t y) =
      fun y ↦ (f y - f y * cos (2 * π * y * t)) / (2 * π ^ 2 * t ^ 2) := by
    funext y
    rw [eq_div_iff hc.ne', ← mul_one_sub, show 2 * π * y * t = 2 * (π * y * t) by ring,
      cos_two_mul_eq_one_sub, sin_eq_mul_sinc, momentKernel]
    ring
  have hint0 : ∫ y, f y = 0 := by simpa [h0] using (eq_integral_mul_cos hf hff 0).symm
  have hcos := integrable_mul_cos hf.integrable t
  rw [heq, integral_div, integral_sub hf.integrable hcos, hint0, ← eq_integral_mul_cos hf hff t]
  exact ⟨(hf.integrable.sub hcos).div_const _, div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le⟩

/-- For `t > 0` with `f(t) ≥ 0`, the positive part of `f k_t` has integral at most that of the
negative part of `y² f(y)`: `∫ f k_t ≤ 0` and `(f k_t)₋ ≤ (y² f)₋`, as `0 ≤ k_t(y) ≤ y²`. -/
private lemma lintegral_ofReal_mul_momentKernel_le {f : ℝ → ℝ} (hf : Admissible 1 f)
    (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ) (h0 : f 0 = 0) {t : ℝ} (ht : 0 < t)
    (hft : 0 ≤ f t) :
    ∫⁻ y, ENNReal.ofReal (f y * momentKernel t y) ≤ ∫⁻ y, ENNReal.ofReal (-(y ^ 2 * f y)) := by
  obtain ⟨hint, hle⟩ := integral_mul_momentKernel_nonpos hf hff h0 ht hft
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, sub_nonpos] at hle
  have hint' : Integrable fun y ↦ -(f y * momentKernel t y) := hint.neg
  refine ((ENNReal.toReal_le_toReal hint.lintegral_lt_top.ne hint'.lintegral_lt_top.ne).1
    hle).trans <| lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal_iff'.2 ?_
  have hk0 : 0 ≤ momentKernel t y := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hk : momentKernel t y ≤ y ^ 2 := mul_le_of_le_one_right (sq_nonneg y) (sinc_sq_le_one _)
  rcases le_or_gt 0 (f y) with hfy | hfy
  · exact .inr (neg_nonpos.2 (mul_nonneg hfy hk0))
  · exact .inl (by nlinarith)

/-- The negative part of `y² f(y)` has finite integral, since `f ≥ 0` on `|y| ≥ r`. -/
private lemma lintegral_ofReal_neg_sq_mul_lt_top {f : ℝ → ℝ} (hf : Integrable f) {r : ℝ}
    (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) : ∫⁻ y, ENNReal.ofReal (-(y ^ 2 * f y)) < ⊤ := by
  refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt
    (hf.abs.const_mul (r ^ 2)).lintegral_lt_top
  rcases lt_or_ge |y| r with hy | hy
  · nlinarith [sq_le_sq.2 (hy.le.trans (le_abs_self r)), neg_abs_le (f y), abs_nonneg (f y)]
  · nlinarith [mul_nonneg (sq_nonneg y) (htail y hy), abs_nonneg (f y)]

set_option doc.verso true in
/-- *Lemma 1 of Gonçalves–Oliveira e Silva–Ramos 2021*, for $`s = +1` and $`d = 1`, with
$`f \ge 0` on an interval $`(0, \varepsilon)` in place of a sequence $`x_n \to 0`: if
$`f \in \mathscr A_+(1)` satisfies $`\hat f = f`, $`f(0) = 0` and $`f \ge 0` on $`|x| \ge r` and
on $`(0, \varepsilon)`, then $`y^2 f(y)` is integrable and $`\int y^2 f(y)\,dy \le 0`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.moment" (autoDeps := true)]
theorem moment_nonpos {f : ℝ → ℝ} (hf : Admissible 1 f) (hff : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ)
    (h0 : f 0 = 0) {r : ℝ} (htail : ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ x : ℝ, 0 < x → x < ε → 0 ≤ f x) :
    Integrable (fun y : ℝ ↦ y ^ 2 * f y) ∧ ∫ y, y ^ 2 * f y ≤ 0 := by
  have hfc := hf.continuous
  have hB := lintegral_ofReal_neg_sq_mul_lt_top hf.integrable htail
  have hk (y : ℝ) : Tendsto (fun t ↦ momentKernel t y) (𝓝[>] 0) (𝓝 (y ^ 2)) := by
    refine (Continuous.tendsto' ?_ 0 _ (by simp [momentKernel])).mono_left nhdsWithin_le_nhds
    unfold momentKernel; fun_prop
  -- Fatou's lemma along `t → 0⁺`
  have hA : ∫⁻ y, ENNReal.ofReal (y ^ 2 * f y) ≤ ∫⁻ y, ENNReal.ofReal (-(y ^ 2 * f y)) :=
    calc ∫⁻ y, ENNReal.ofReal (y ^ 2 * f y)
        = ∫⁻ y, liminf (fun t ↦ ENNReal.ofReal (f y * momentKernel t y)) (𝓝[>] 0) :=
          lintegral_congr fun y ↦ (ENNReal.tendsto_ofReal <|
            mul_comm (y ^ 2) (f y) ▸ (hk y).const_mul (f y)).liminf_eq.symm
      _ ≤ liminf (fun t ↦ ∫⁻ y, ENNReal.ofReal (f y * momentKernel t y)) (𝓝[>] 0) :=
          lintegral_liminf_le fun t ↦ by unfold momentKernel; fun_prop
      _ ≤ _ := liminf_le_of_frequently_le' (eventually_of_mem (Ioo_mem_nhdsGT hε) fun t ht ↦
          lintegral_ofReal_mul_momentKernel_le hf hff h0 ht.1 (hpos t ht.1 ht.2)).frequently
  have hint : Integrable fun y : ℝ ↦ y ^ 2 * f y := by
    refine ⟨by fun_prop, hasFiniteIntegral_iff_eNorm.2 <| (lintegral_mono fun y ↦ ?_).trans_lt <|
      (lintegral_add_left (by fun_prop) _).trans_lt (ENNReal.add_lt_top.2 ⟨hA.trans_lt hB, hB⟩)⟩
    rw [Real.eNorm_eq_ofReal_abs, abs_eq_max_neg, ENNReal.ofReal_max]
    exact max_le le_self_add le_add_self
  exact ⟨hint, (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint).trans_le
    (sub_nonpos.2 (ENNReal.toReal_mono hB.ne hA))⟩

end SignUncertainty
