import ForMathlib.Analysis.Distribution.SchwartzSpace.Fourier
import ForMathlib.Analysis.Distribution.TemperateGrowth.Convolution
import SignUncertainty.UpperBound.Upper
/-!
# From negativity near the origin to Schwartz strict-origin functions

This file proves Proposition 3 and Lemma 4 of §2.2 of Gonçalves–Oliveira e Silva–Ramos 2021,
combined in `strict_origin_schwartz`; these are results of that paper, not of the manuscript.
Together with Step 1 of §2.1 of Gonçalves–Oliveira e Silva–Ramos 2021 they give the
strict-origin approximation (2.14) of Gonçalves–Oliveira e Silva–Ramos 2021
(`strictOriginApproximation` in `Regularity.lean`), which the manuscript cites in the proof of
Proposition 2.2 for `s = +1`.

Let `F ∈ 𝒜₊(1)` be self-dual with `F ≥ 0` on `|x| ≥ r`, taking negative values arbitrarily close
to `0⁺`.

* (The proof of Proposition 3 of Gonçalves–Oliveira e Silva–Ramos 2021, which states
  `Ã₊(1) ≤ A₊(1)`.) For `x₀ > 0` small with `F(x₀) < 0`, `G = F(· - x₀) + F(· + x₀) + 2F` has
  `Ĝ = (2 + 2 cos(2πx₀·)) F`. That proof dilates `G` and then adds its Fourier transform; here no
  dilation is needed: `H = G + Ĝ` is self-dual with `H(0) ≤ 2F(x₀) < 0` and `H ≥ 0` on
  `|x| ≥ r + x₀`.
* (Lemma 4 of Gonçalves–Oliveira e Silva–Ramos 2021.) With `φ_δ = ψ_δ * ψ_δ` for a smooth bump
  `ψ_δ ≥ 0` supported in `[-δ, δ]`, `g = H * φ_δ` and `u = g φ̂_δ`, the Schwartz function
  `h = u + û` is self-dual, `h(0) < 0`, and `h ≥ 0` on `|x| ≥ r + x₀ + 2δ`.

In the formalization (`strictOrigin_averaged`, `strictOrigin_kernel`, `strictOrigin_regularize`)
the averaged function is `H = F(· - x₀) + F(· + x₀) + 4F + 2 cos(2πx₀·) F`, the bump has radius
`ε/2 = δ`, and `u` is the Schwartz map `g • φ̂` (`g` has bounded derivatives of all orders). The
transform `û(ξ) = ∫ φ(t) H(ξ + t) φ̂(ξ + t) dt` comes from the convolution theorem
`ĝ = Ĥ φ̂ = H φ̂` and the multiplication formula `𝓕(g φ̂)(ξ) = ∫ φ(t) ĝ(ξ + t) dt`; the real
Schwartz function `h` is the real part of `u + û`.

## References

* Gonçalves–Oliveira e Silva–Ramos 2021: F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos,
  *On regularity and mass concentration phenomena for the sign uncertainty principle*,
  J. Geom. Anal. 31 (2021), arXiv:2003.10765v2.
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform SchwartzMap Convolution ContDiff Pointwise

namespace SignUncertainty

/-! ### Fourier transforms of real functions -/

/-- The convolution theorem for real integrable functions. -/
private lemma strictOrigin_fourierC_conv {f₁ f₂ : ℝ → ℝ} (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) (ξ : ℝ) :
    𝓕 (fun x ↦ ((f₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] f₂) x : ℂ)) ξ =
      𝓕 (fun x ↦ (f₁ x : ℂ)) ξ * 𝓕 (fun x ↦ (f₂ x : ℂ)) ξ := by
  have hconv : (fun x ↦ ((f₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] f₂) x : ℂ)) =
      (fun t ↦ (f₁ t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] fun t ↦ (f₂ t : ℂ) := by
    ext x
    simp [convolution_mul, ← integral_complex_ofReal]
  rw [hconv]
  exact Real.fourier_mul_convolution_eq h₁.ofReal h₂.ofReal ξ

/-! ### Translate averaging: the proof of Proposition 3 of Gonçalves–Oliveira e Silva–Ramos 2021 -/

/-- An integrable function times a continuous cosine is integrable. -/
private lemma strictOrigin_integrable_mul_cos {h : ℝ → ℝ} (hh : Integrable h) {φ : ℝ → ℝ}
    (hφ : Continuous φ) : Integrable fun x ↦ h x * Real.cos (φ x) :=
  hh.mul_bdd (c := 1) (by fun_prop) (.of_forall fun _ ↦ Real.abs_cos_le_one _)

/-- The construction in the proof of Proposition 3 of Gonçalves–Oliveira e Silva–Ramos 2021
(translate averaging, `s = +1`), without its dilation: from a continuous even integrable
self-dual `g` with `g(0) ≤ 0`, `g(a) < 0` and `g ≥ 0` on `|x| ≥ r`, the function
`H = g(· - a) + g(· + a) + 4g + 2 cos(2πa·) g` is self-dual with `H(0) = 2g(a) + 6g(0) < 0`
and `H ≥ 0` on `|x| ≥ r + a`. -/
private lemma strictOrigin_averaged {g : ℝ → ℝ} (hc : Continuous g) (he : ∀ x, g (-x) = g x)
    (hgi : Integrable g) (hgF : ∀ ξ, 𝓕 (fun x ↦ (g x : ℂ)) ξ = g ξ) (h0 : g 0 ≤ 0) {r : ℝ}
    (htail : ∀ x, r ≤ |x| → 0 ≤ g x) {a : ℝ} (ha0 : 0 < a) (ha : g a < 0) :
    ∃ H : ℝ → ℝ, Continuous H ∧ (∀ x, H (-x) = H x) ∧ Integrable H ∧
      (∀ ξ, 𝓕 (fun x ↦ (H x : ℂ)) ξ = H ξ) ∧ H 0 < 0 ∧ ∀ x, r + a ≤ |x| → 0 ≤ H x := by
  have hF : ∀ ξ, ∫ x, g x * Real.cos (2 * π * x * ξ) = g ξ := fun ξ ↦ Complex.ofReal_injective <|
    (Real.fourier_real_ofReal_eq_integral_mul_cos he hgi ξ).symm.trans (hgF ξ)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ x, f x =
      g (x - a) + g (x + a) + 4 * g x + 2 * Real.cos (2 * π * a * x) * g x :=
    ⟨_, fun _ ↦ rfl⟩
  have hfe : ∀ x, f (-x) = f x := fun x ↦ by
    simp only [hf, ← neg_add', show -x + a = -(x - a) by ring, he, mul_neg, Real.cos_neg]
    ring
  have hfi : Integrable f := by
    rw [funext hf]
    exact (((hgi.comp_sub_right a).add (hgi.comp_add_right a)).add (hgi.const_mul 4)).add
      (hgi.bdd_mul (c := 2) (by fun_prop) (.of_forall fun _ ↦ by simp [Real.abs_cos_le_one]))
  have hfF : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = f ξ := by
    intro ξ
    rw [Real.fourier_real_ofReal_eq_integral_mul_cos hfe hfi, Complex.ofReal_inj]
    have hI : ∀ η, Integrable fun x ↦ g x * Real.cos (2 * π * x * η) := fun η ↦
      strictOrigin_integrable_mul_cos hgi (by fun_prop)
    have i1 : Integrable fun x ↦ g (x - a) * Real.cos (2 * π * x * ξ) :=
      strictOrigin_integrable_mul_cos (hgi.comp_sub_right a) (by fun_prop)
    have i2 : Integrable fun x ↦ g (x + a) * Real.cos (2 * π * x * ξ) :=
      strictOrigin_integrable_mul_cos (hgi.comp_add_right a) (by fun_prop)
    have h12 : (∫ x, g (x - a) * Real.cos (2 * π * x * ξ)) +
        ∫ x, g (x + a) * Real.cos (2 * π * x * ξ) = 2 * Real.cos (2 * π * a * ξ) * g ξ := by
      have e1 := integral_sub_right_eq_self (μ := volume)
        (fun y ↦ g y * Real.cos (2 * π * (y + a) * ξ)) a
      have e2 := integral_add_right_eq_self (μ := volume)
        (fun y ↦ g y * Real.cos (2 * π * (y - a) * ξ)) a
      simp only [sub_add_cancel, add_sub_cancel_right] at e1 e2
      rw [e1, e2, ← integral_add, ← hF, ← integral_const_mul]
      · congr 1 with y
        rw [show 2 * π * (y + a) * ξ = 2 * π * y * ξ + 2 * π * a * ξ by ring,
          show 2 * π * (y - a) * ξ = 2 * π * y * ξ - 2 * π * a * ξ by ring, Real.cos_add,
          Real.cos_sub]
        ring
      all_goals exact strictOrigin_integrable_mul_cos hgi (by fun_prop)
    have hf' : ∀ x, f x * Real.cos (2 * π * x * ξ) = g (x - a) * Real.cos (2 * π * x * ξ) +
        g (x + a) * Real.cos (2 * π * x * ξ) + 4 * (g x * Real.cos (2 * π * x * ξ)) +
        (g x * Real.cos (2 * π * x * (ξ - a)) + g x * Real.cos (2 * π * x * (ξ + a))) := fun x ↦ by
      rw [hf, show 2 * π * x * (ξ - a) = 2 * π * x * ξ - 2 * π * a * x by ring,
        show 2 * π * x * (ξ + a) = 2 * π * x * ξ + 2 * π * a * x by ring, Real.cos_sub,
        Real.cos_add]
      ring
    rw [funext hf', integral_add ((i1.fun_add i2).fun_add ((hI ξ).const_mul 4))
      ((hI _).fun_add (hI _)), integral_add (i1.fun_add i2) ((hI ξ).const_mul 4),
      integral_add i1 i2, h12, integral_const_mul, integral_add (hI _) (hI _), hF, hF, hF, hf]
    ring
  refine ⟨f, by rw [funext hf]; fun_prop, hfe, hfi, hfF, ?_, fun x hx ↦ ?_⟩
  · rw [hf, zero_sub, zero_add, he, mul_zero, Real.cos_zero]
    linarith
  · have h3 : 0 ≤ g x := htail x (by linarith)
    rw [hf]
    linarith [htail _ (show r ≤ |x - a| by linarith [abs_sub_abs_le_abs_sub x a, abs_of_pos ha0]),
      htail _ (show r ≤ |x + a| by linarith [abs_sub_abs_le_abs_add x a, abs_of_pos ha0]),
      mul_nonneg h3 (show 0 ≤ 1 + Real.cos (2 * π * a * x) by
        linarith [Real.neg_one_le_cos (2 * π * a * x)])]

/-! ### Schwartz regularization: Lemma 4 of Gonçalves–Oliveira e Silva–Ramos 2021 -/

/-- The smoothing kernel `φ = ψ * ψ` for a bump `ψ` supported in `(-ε/2, ε/2)`: smooth, even,
nonnegative, supported in `(-ε, ε)`, positive at `0`, with Fourier transform `ψ̂² ≥ 0`. -/
private lemma strictOrigin_kernel {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, φ (-x) = φ x) ∧
      (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≠ 0 → |x| < ε) ∧ 0 < φ 0 ∧
      ∃ Φ : ℝ → ℝ, (∀ ξ, 𝓕 (fun x ↦ (φ x : ℂ)) ξ = Φ ξ) ∧ (∀ ξ, 0 ≤ Φ ξ) ∧ 0 < Φ 0 ∧
        (∀ ξ, Φ (-ξ) = Φ ξ) := by
  set b : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hψc : HasCompactSupport b := b.hasCompactSupport
  have hψs : ContDiff ℝ ∞ b := b.contDiff
  have hψn : ∀ x, 0 ≤ b x := fun x ↦ b.nonneg
  have hψi : Integrable b := hψs.continuous.integrable_of_hasCompactSupport hψc
  have hψsupp : ∀ x, b x ≠ 0 → |x| < ε / 2 := fun x hx ↦ by
    simpa [b.support_eq, Real.dist_eq] using Function.mem_support.2 hx
  have hψ0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  set φ : ℝ → ℝ := b ⋆[ContinuousLinearMap.mul ℝ ℝ] b with hφ
  have hφn : ∀ x, 0 ≤ φ x := fun x ↦ by
    rw [hφ, convolution_mul]
    exact integral_nonneg fun t ↦ mul_nonneg (hψn _) (hψn _)
  have hφsupp : ∀ x, φ x ≠ 0 → |x| < ε := fun x hx ↦ by
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      Set.mem_add.1 (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) hx)
    linarith [abs_add_le y z, hψsupp y hy, hψsupp z hz]
  have hφ0 : 0 < φ 0 := by
    rw [hφ, convolution_mul]
    exact (by fun_prop : Continuous fun t ↦ b t * b (0 - t))
      |>.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) hψc.mul_right
      (fun t ↦ mul_nonneg (hψn _) (hψn _)) (by simp [hψ0])
  set c : ℝ → ℝ := fun ξ ↦ ∫ x, b x * Real.cos (2 * π * x * ξ) with hc
  have hc0 : 0 < c 0 := by
    simp only [hc, mul_zero, Real.cos_zero, mul_one]
    exact hψs.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) hψc hψn
      (by simp [hψ0])
  refine ⟨φ, hψc.contDiff_convolution_right _ hψi.locallyIntegrable hψs, hψc.convolution _ hψc,
    fun x ↦ convolution_neg_of_neg_eq _ (.of_forall b.neg) (.of_forall b.neg), hφn, hφsupp, hφ0,
    c ^ 2, fun ξ ↦ ?_, fun ξ ↦ sq_nonneg _, pow_pos hc0 2,
    fun ξ ↦ by simp only [Pi.pow_apply, hc, mul_neg, Real.cos_neg]⟩
  rw [Pi.pow_apply, hφ, strictOrigin_fourierC_conv hψi hψi,
    Real.fourier_real_ofReal_eq_integral_mul_cos b.neg hψi]
  push_cast
  ring

/-- Lemma 4 of Gonçalves–Oliveira e Silva–Ramos 2021 for `d = 1` (Schwartz regularization): a
continuous even integrable self-dual `H` with `H < 0` on `[-ε, ε]` and `H ≥ 0` on `|x| ≥ ρ`
gives a real even self-dual Schwartz function `h = u + û`, `u = (H * φ) φ̂`, with `h(0) < 0` and
`h ≥ 0` on `|x| ≥ ρ + ε`. -/
private lemma strictOrigin_regularize {H : ℝ → ℝ} (hc : Continuous H) (he : ∀ x, H (-x) = H x)
    (hi : Integrable H) (hF : ∀ ξ, 𝓕 (fun x ↦ (H x : ℂ)) ξ = H ξ) {ρ : ℝ}
    (ht : ∀ x, ρ ≤ |x| → 0 ≤ H x) {ε : ℝ} (hε : 0 < ε) (hneg : ∀ x, |x| ≤ ε → H x < 0) :
    ∃ h : 𝓢(ℝ, ℝ), (∀ x, h (-x) = h x) ∧ 𝓕 (fun x ↦ (h x : ℂ)) = (fun x ↦ (h x : ℂ)) ∧ h 0 < 0 ∧
      ∀ x, ρ + ε ≤ |x| → 0 ≤ h x := by
  obtain ⟨φ, hφs, hφc, hφe, hφn, hφsupp, hφ0, Φ, hφF, hΦn, hΦ0, hΦe⟩ := strictOrigin_kernel hε
  have hφi : Integrable φ := hφs.continuous.integrable_of_hasCompactSupport hφc
  have hH0 : H 0 < 0 := hneg 0 (by simpa using hε.le)
  have hHφ : ∀ t, 0 ≤ -(H t * φ t) := fun t ↦ by
    by_cases h0 : φ t = 0
    · simp [h0]
    · nlinarith [hneg t (hφsupp t h0).le, hφn t]
  set ΦS : 𝓢(ℝ, ℂ) := 𝓕 ((hφc.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφs))
  have hΦS : ∀ ξ, ΦS ξ = Φ ξ := hφF
  have hΦc : Continuous Φ :=
    (Complex.continuous_re.comp ΦS.continuous).congr fun ξ ↦ by simp [hΦS]
  set g : ℝ → ℝ := H ⋆[ContinuousLinearMap.mul ℝ ℝ] φ with hgdef
  have hg : g.HasTemperateGrowth := hφc.hasTemperateGrowth_convolution_right _ hi hφs
  have hgi : Integrable g := hi.integrable_convolution _ hφi
  have hge : ∀ x, g (-x) = g x := fun x ↦
    convolution_neg_of_neg_eq _ (.of_forall he) (.of_forall hφe)
  have hgF : ∀ ξ, 𝓕 (fun x ↦ (g x : ℂ)) ξ = ((H ξ * Φ ξ : ℝ) : ℂ) := fun ξ ↦ by
    rw [hgdef, strictOrigin_fourierC_conv hi hφi, hF, hφF, Complex.ofReal_mul]
  have hgt : ∀ x, ρ + ε ≤ |x| → 0 ≤ g x := fun x hx ↦ by
    rw [hgdef, convolution_mul]
    refine integral_nonneg fun t ↦ ?_
    by_cases h0 : φ (x - t) = 0
    · simp [h0]
    · exact mul_nonneg (ht t (by linarith [hφsupp _ h0, abs_sub_abs_le_abs_sub x t])) (hφn _)
  have hg0 : g 0 < 0 := by
    simpa [hgdef, convolution_mul, hφe, integral_neg] using
      (hc.mul hφs.continuous).neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
        hφc.mul_left.neg hHφ (neg_ne_zero.2 (mul_neg_of_neg_of_pos hH0 hφ0).ne)
  set uS : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ g ΦS with huSdef
  have huS : ∀ x, uS x = ((g x * Φ x : ℝ) : ℂ) := fun x ↦ by
    rw [huSdef, SchwartzMap.smulLeftCLM_apply_apply hg, hΦS, Complex.real_smul, Complex.ofReal_mul]
  have huSe : ∀ x, uS (-x) = uS x := fun x ↦ by rw [huS, huS, hge, hΦe]
  set v : ℝ → ℝ := fun ξ ↦ ∫ t, φ t * (H (ξ + t) * Φ (ξ + t)) with hvdef
  have hvS : ∀ ξ, 𝓕 uS ξ = v ξ := fun ξ ↦ by
    have hu : ⇑uS = fun x ↦ g x * 𝓕 (fun t ↦ (φ t : ℂ)) x :=
      funext fun x ↦ by rw [huS, Complex.ofReal_mul, ← hφF]
    rw [SchwartzMap.fourier_coe, hu]
    refine (Real.fourier_mul_fourier_eq_integral hgi.ofReal hφi.ofReal ξ).trans <|
      (integral_congr_ae (.of_forall fun t ↦ ?_)).trans integral_complex_ofReal
    change φ t * 𝓕 (fun x ↦ (g x : ℂ)) (ξ + t) = _
    rw [hgF, ← Complex.ofReal_mul]
  have hve : ∀ ξ, v (-ξ) = v ξ := fun ξ ↦ Complex.ofReal_injective <|
    (hvS (-ξ)).symm.trans <| (Function.Even.fourier huSe ξ).trans (hvS ξ)
  have hvt : ∀ ξ, ρ + ε ≤ |ξ| → 0 ≤ v ξ := fun ξ hξ ↦ integral_nonneg fun t ↦ by
    by_cases h0 : φ t = 0
    · simp [h0]
    · exact mul_nonneg (hφn t)
        (mul_nonneg (ht _ (by linarith [hφsupp t h0, abs_sub_abs_le_abs_add ξ t])) (hΦn _))
  have hv0 : v 0 < 0 := by
    simpa [hvdef, integral_neg] using
      (hφs.continuous.mul (hc.mul hΦc)).neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (x := 0) hφc.mul_right.neg
        (fun t ↦ show 0 ≤ -(φ t * (H t * Φ t)) by nlinarith [hHφ t, hΦn t])
        (neg_ne_zero.2 (mul_ne_zero hφ0.ne' (mul_neg_of_neg_of_pos hH0 hΦ0).ne))
  set hS : 𝓢(ℝ, ℂ) := uS + 𝓕 uS with hSdef
  have hSx : ∀ x, hS x = ((g x * Φ x + v x : ℝ) : ℂ) := fun x ↦ by
    rw [hSdef, add_apply, huS, hvS, Complex.ofReal_add]
  have hSF : 𝓕 hS = hS := by
    rw [hSdef, FourierAdd.fourier_add, SchwartzMap.fourier_fourier_of_even huSe, add_comm]
  set h : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM Complex.reCLM hS with hdef
  have hh : ∀ x, h x = g x * Φ x + v x := fun x ↦ by
    rw [hdef, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, hSx, Complex.ofReal_re]
  have hhS : (fun x ↦ (h x : ℂ)) = ⇑hS := funext fun x ↦ by rw [hh, hSx]
  refine ⟨h, fun x ↦ by rw [hh, hh, hge, hΦe, hve], ?_,
    by rw [hh]; linarith [mul_neg_of_neg_of_pos hg0 hΦ0],
    fun x hx ↦ by rw [hh]; exact add_nonneg (mul_nonneg (hgt x hx) (hΦn x)) (hvt x hx)⟩
  rw [hhS, ← SchwartzMap.fourier_coe, hSF]

set_option doc.verso true in
/-- *Proposition 3 and Lemma 4 of Gonçalves–Oliveira e Silva–Ramos 2021*, combined; not a result
of the manuscript. A self-dual $`F \in \mathscr A_+(1)` with tail radius $`r` and negative values
arbitrarily close to $`0^+` gives, for every $`R > r`, a Schwartz $`h \in \mathscr A_+(1)` with
$`\hat h = h`, $`h(0) < 0` and $`r(h) < R`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.strict-origin-schwartz" (autoDeps := true)]
theorem strict_origin_schwartz {F : ℝ → ℝ} (hF : Admissible 1 F)
    (hFF : ∀ ξ, 𝓕 (fun x ↦ (F x : ℂ)) ξ = F ξ) {r : ℝ} (htail : ∀ x, r ≤ |x| → 0 ≤ F x)
    (hneg : ∀ ε, 0 < ε → ∃ x, 0 < x ∧ x < ε ∧ F x < 0) {R : ℝ} (hR : r < R) :
    ∃ h : 𝓢(ℝ, ℝ), Admissible 1 h ∧ 𝓕 (fun x ↦ (h x : ℂ)) = (fun x ↦ (h x : ℂ)) ∧ h 0 < 0 ∧
      signRadius h < R := by
  obtain ⟨x₁, hx₁0, -, hx₁⟩ := hneg 1 one_pos
  have hr0 : 0 < r := by by_contra! hr; linarith [htail x₁ (by rw [abs_of_pos hx₁0]; linarith)]
  obtain ⟨a, ha0, haR, ha⟩ := hneg ((R - r) / 4) (by linarith)
  obtain ⟨H, hHc, hHe, hHi, hHF, hH0, hHt⟩ := strictOrigin_averaged hF.continuous hF.even
    hF.integrable hFF (by simpa using hF.origin) htail ha0 ha
  obtain ⟨ε₀, hε₀, hHneg⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (hHc.continuousAt.eventually (gt_mem_nhds hH0))
  set ε := min ε₀ ((R - r) / 4)
  have hε : 0 < ε := lt_min hε₀ (by linarith)
  obtain ⟨h, hhe, hhF, hh0, hht⟩ := strictOrigin_regularize hHc hHe hHi hHF hHt hε
    fun x hx ↦ hHneg (mem_closedBall_zero_iff.2 (hx.trans (min_le_left _ _)))
  have hre : ∀ ξ, fourierRe h ξ = h ξ := fun ξ ↦ by simp [fourierRe, hhF]
  refine ⟨h, ⟨Function.ne_iff.2 ⟨0, hh0.ne⟩, h.continuous, hhe, h.integrable,
    h.integrable.congr (.of_forall fun ξ ↦ (hre ξ).symm), ⟨_, hht⟩,
    ⟨r + a + ε, fun ξ hξ ↦ by simpa [hre] using hht ξ hξ⟩, (hre 0).trans_le hh0.le,
    (one_mul (h 0)).trans_le hh0.le⟩, hhF, hh0, ?_⟩
  exact lt_of_le_of_lt (csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ ⟨by positivity, hht⟩)
    (by linarith [min_le_right ε₀ ((R - r) / 4)])

end SignUncertainty
