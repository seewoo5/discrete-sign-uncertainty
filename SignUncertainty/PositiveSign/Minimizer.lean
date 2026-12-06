import ForMathlib.Analysis.Fourier.Inversion
import ForMathlib.MeasureTheory.Function.L1Space.Integrable
import SignUncertainty.LowerBound.Compactness
import SignUncertainty.NegativeSign.Uniqueness
/-!
# Existence of a minimizer for `A₊(1)`

This file proves a result of §3 of Gonçalves–Oliveira e Silva–Steinerberger 2017, not of the
manuscript: `A₊(1)` is attained by a self-dual function. Gonçalves–Oliveira e Silva–Ramos 2021
cite it in Step 1 of their §2.1. The formalization uses it to prove the strict-origin
approximation (2.14) of Gonçalves–Oliveira e Silva–Ramos 2021 (`strictOriginApproximation` in
`Regularity.lean`), which the manuscript cites in the proof of Proposition 2.4 for `s = +1`.

* Gonçalves–Oliveira e Silva–Steinerberger 2017: F. Gonçalves, D. Oliveira e Silva,
  S. Steinerberger, *Hermite polynomials, linear flows on the torus, and an uncertainty principle
  for roots*, J. Math. Anal. Appl. 451 (2017).
* Gonçalves–Oliveira e Silva–Ramos 2021: F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos,
  *On regularity and mass concentration phenomena for the sign uncertainty principle*,
  J. Geom. Anal. 31 (2021), arXiv:2003.10765v2.

A minimizing sequence of `L¹`-normalized self-dual functions is bounded in `L²`. A weak
limit `F₀` is integrable, a.e. nonnegative beyond every radius above `A₊(1)`, has `∫ F₀ ≤ 0`, and
satisfies `∫ F₀ 𝒞g = ∫ F₀ g` for smooth compactly supported `g`. It is not a.e. zero, because
otherwise the mass would concentrate on a bounded interval where the functions tend to zero
uniformly. Its cosine transform `F = 𝒞F₀` is a continuous even representative of `F₀` with
`F̂ = F`; normalized, it is the minimizer. The argument parallels the proof of Proposition 3.4 of
the manuscript in `Compactness.lean`.
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform

namespace SignUncertainty

open Filter Topology
open scoped InnerProductSpace ContDiff

/-! ### Fourier transforms of even functions -/

/-- A continuous even integrable real function with integrable Fourier transform. -/
structure MinimizerReg (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  even : ∀ x, f (-x) = f x
  int : Integrable f
  intF : Integrable (𝓕 (fun x ↦ (f x : ℂ)))

lemma minimizer_fourierC_eq {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (hi : Integrable f) (ξ : ℝ) :
    𝓕 (fun x ↦ (f x : ℂ)) ξ = (fourierRe f ξ : ℂ) := by
  rw [fourierRe, Real.fourier_real_ofReal_eq_integral_mul_cos he hi, Complex.ofReal_re]

/-- The cosine transform of an integrable function is continuous. -/
lemma minimizer_continuous_cosTransform {g : ℝ → ℝ} (hi : Integrable g) :
    Continuous (cosTransform g) :=
  continuous_of_dominated (bound := fun x ↦ |g x|) (fun ξ ↦ hi.1.mul (by fun_prop))
    (fun ξ ↦ .of_forall fun x ↦ (norm_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
    hi.abs (.of_forall fun x ↦ by fun_prop)

lemma minimizer_cosTransform_neg (g : ℝ → ℝ) (ξ : ℝ) :
    cosTransform g (-ξ) = cosTransform g ξ := by
  simp [cosTransform]

/-- **Fourier inversion** for even functions: the transform of `f̂` is `f`. -/
lemma MinimizerReg.fourierC_fourierRe {f : ℝ → ℝ} (hf : MinimizerReg f) (ξ : ℝ) :
    𝓕 (fun x ↦ (fourierRe f x : ℂ)) ξ = f ξ := by
  rw [← funext (minimizer_fourierC_eq hf.even hf.int)]
  exact hf.int.complex_ofReal.fourier_fourier_eq_of_even hf.intF (fun x ↦ congrArg _ (hf.even x))
    (Complex.continuous_ofReal.comp hf.cont).continuousAt

lemma MinimizerReg.fourierRe_reg {f : ℝ → ℝ} (hf : MinimizerReg f) :
    MinimizerReg (fourierRe f) :=
  have hfun : fourierRe f = cosTransform f :=
    funext fun ξ ↦ congrArg Complex.re (fourierC_eq_cosTransform hf.even hf.int ξ)
  ⟨hfun ▸ minimizer_continuous_cosTransform hf.int, hfun ▸ minimizer_cosTransform_neg f,
    hf.intF.re, hf.int.ofReal.congr (.of_forall fun ξ ↦ (hf.fourierC_fourierRe ξ).symm)⟩

/-- The Fourier transform of a dilation. -/
lemma minimizer_fourierC_dilate (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (fun x ↦ (f (c * x) : ℂ)) ξ = ((c⁻¹ : ℝ) : ℂ) * 𝓕 (fun x ↦ (f x : ℂ)) (ξ / c) := by
  have h := Real.fourier_comp_mul_left (fun x ↦ (f x : ℂ)) hc.ne' ξ
  rwa [abs_of_pos (inv_pos.2 hc), Complex.real_smul] at h

lemma minimizer_fourierRe_dilate (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    fourierRe (fun x ↦ f (c * x)) ξ = c⁻¹ * fourierRe f (ξ / c) :=
  (congrArg Complex.re (minimizer_fourierC_dilate f hc ξ)).trans (Complex.re_ofReal_mul _ _)

lemma MinimizerReg.dilate {f : ℝ → ℝ} (hf : MinimizerReg f) {c : ℝ} (hc : 0 < c) :
    MinimizerReg (fun x ↦ f (c * x)) :=
  ⟨hf.cont.comp (continuous_const_mul c), fun x ↦ by simp [hf.even],
    hf.int.comp_mul_left' hc.ne', ((hf.intF.comp_div hc.ne').const_mul _).congr
      (.of_forall fun ξ ↦ (minimizer_fourierC_dilate f hc ξ).symm)⟩

/-- `f + f̂` is self-dual. -/
lemma MinimizerReg.fourierC_add {f : ℝ → ℝ} (hf : MinimizerReg f) (ξ : ℝ) :
    𝓕 (fun x ↦ ((f + fourierRe f) x : ℂ)) ξ = ((f + fourierRe f) ξ : ℂ) := by
  simp only [Pi.add_apply, Complex.ofReal_add]
  rw [Real.fourier_fun_add hf.int.complex_ofReal hf.fourierRe_reg.int.complex_ofReal,
    minimizer_fourierC_eq hf.even hf.int, hf.fourierC_fourierRe, add_comm]

lemma minimizer_cosTransform_of_selfDual {g : ℝ → ℝ} (he : ∀ x, g (-x) = g x)
    (hi : Integrable g) (hs : ∀ ξ, 𝓕 (fun x ↦ (g x : ℂ)) ξ = g ξ) (ξ : ℝ) :
    cosTransform g ξ = g ξ :=
  Complex.ofReal_injective <| (fourierC_eq_cosTransform he hi ξ).symm.trans (hs ξ)

lemma minimizer_integral_of_selfDual {g : ℝ → ℝ} (he : ∀ x, g (-x) = g x) (hi : Integrable g)
    (hs : ∀ ξ, 𝓕 (fun x ↦ (g x : ℂ)) ξ = g ξ) : ∫ x, g x = g 0 := by
  simpa [cosTransform] using minimizer_cosTransform_of_selfDual he hi hs 0

/-! ### Normalized self-dual functions -/

/-- An `L¹`-normalized self-dual function with `∫ g ≤ 0`, nonnegative on `|x| ≥ R`. -/
structure MinimizerCand (R : ℝ) (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  even : ∀ x, g (-x) = g x
  int : Integrable g
  self_dual : ∀ ξ, 𝓕 (fun x ↦ (g x : ℂ)) ξ = g ξ
  integral_nonpos : ∫ x, g x ≤ 0
  integral_abs : ∫ x, |g x| = 1
  tail : ∀ x, R ≤ |x| → 0 ≤ g x

namespace MinimizerCand

variable {R : ℝ} {g : ℝ → ℝ}

lemma mono (h : MinimizerCand R g) {R' : ℝ} (hR : R ≤ R') : MinimizerCand R' g :=
  { h with tail := fun x hx ↦ h.tail x (hR.trans hx) }

lemma cosTransform_eq (h : MinimizerCand R g) (ξ : ℝ) : cosTransform g ξ = g ξ :=
  minimizer_cosTransform_of_selfDual h.even h.int h.self_dual ξ

lemma abs_le_one (h : MinimizerCand R g) (x : ℝ) : |g x| ≤ 1 := by
  rw [← h.cosTransform_eq x, ← h.integral_abs]
  exact norm_integral_le_of_norm_le (G := ℝ) h.int.abs (.of_forall fun y ↦ (norm_mul _ _).trans_le
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))

lemma memLp_two (h : MinimizerCand R g) : MemLp g 2 :=
  (memLp_two_iff_integrable_sq h.cont.aestronglyMeasurable).2 <| h.int.abs.mono'
    (h.cont.pow 2).aestronglyMeasurable (.of_forall fun x ↦ (norm_pow _ _).trans_le <|
      (sq _).trans_le (mul_le_of_le_one_left (abs_nonneg _) (h.abs_le_one x)))

lemma integral_mul_self_le (h : MinimizerCand R g) : ∫ x, g x * g x ≤ 1 :=
  (integral_mono (h.memLp_two.integrable_mul h.memLp_two) h.int.abs fun x ↦
    (abs_mul_abs_self (g x)).symm.trans_le
      (mul_le_of_le_one_left (abs_nonneg _) (h.abs_le_one x))).trans_eq h.integral_abs

lemma zero_nonpos (h : MinimizerCand R g) : g 0 ≤ 0 :=
  minimizer_integral_of_selfDual h.even h.int h.self_dual ▸ h.integral_nonpos

lemma admissible (h : MinimizerCand R g) : Admissible 1 g :=
  have hre : ∀ ξ, fourierRe g ξ = g ξ := fun ξ ↦ congrArg Complex.re (h.self_dual ξ)
  ⟨fun h0 ↦ by simpa [h0] using h.integral_abs, h.cont, h.even, h.int,
    h.int.congr (.of_forall fun ξ ↦ (hre ξ).symm), ⟨R, h.tail⟩,
    ⟨R, fun ξ hξ ↦ by simpa [hre] using h.tail ξ hξ⟩, (hre 0).trans_le h.zero_nonpos,
    (one_mul _).trans_le h.zero_nonpos⟩

end MinimizerCand

/-- Normalizing a nonzero continuous self-dual function by its `L¹` norm. -/
lemma minimizer_normalize {g : ℝ → ℝ} {R : ℝ} (hc : Continuous g) (he : ∀ x, g (-x) = g x)
    (hi : Integrable g) (hs : ∀ ξ, 𝓕 (fun x ↦ (g x : ℂ)) ξ = g ξ) (h0 : ∫ x, g x ≤ 0)
    (ht : ∀ x, R ≤ |x| → 0 ≤ g x) (hne : ∃ x, g x ≠ 0) :
    MinimizerCand R ((∫ y, |g y|)⁻¹ • g) :=
  have hc0 : 0 < ∫ y, |g y| :=
    (integral_pos_iff_support_of_nonneg (fun y ↦ abs_nonneg _) hi.abs).2
      (hc.abs.isOpen_support.measure_pos volume (hne.imp fun x ↦ abs_ne_zero.2))
  ⟨hc.const_smul _, fun x ↦ by simp [he], hi.smul _,
    fun ξ ↦ by simp [Real.fourier_const_mul, hs], (integral_smul _ g).trans_le
      (smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hc0.le) h0),
    by simp_rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc0, integral_const_mul,
      inv_mul_cancel₀ hc0.ne'],
    fun x hx ↦ smul_nonneg (inv_nonneg.2 hc0.le) (ht x hx)⟩

/-! ### Self-dual near-minimizers -/

lemma minimizer_signRadius_nonneg (g : ℝ → ℝ) : 0 ≤ signRadius g :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Points of the defining set of `r(g)` just above `r(g)`. -/
lemma minimizer_exists_mem_lt {g : ℝ → ℝ} (hg : EventuallyNonneg g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a, 0 < a ∧ a < signRadius g + δ ∧ ∀ x, a ≤ |x| → 0 ≤ g x := by
  obtain ⟨r, hr⟩ := hg
  obtain ⟨a, ⟨ha0, ha⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {r | 0 < r ∧ ∀ x, r ≤ |x| → 0 ≤ g x})
    ⟨max r 1, one_pos.trans_le (le_max_right _ _), fun x hx ↦ hr x ((le_max_left _ _).trans hx)⟩
    (lt_add_of_pos_right _ hδ)
  exact ⟨a, ha0, hlt, ha⟩

/-- Tail radii `a` of `f` and `b` of `f̂` with `ab < T²`. -/
lemma minimizer_exists_radii {f : ℝ → ℝ} (hf : Admissible 1 f) {T : ℝ} (hT : 0 < T)
    (hlt : √(signRadius f * signRadius ((1 : ℝ) • fourierRe f)) < T) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b < T ^ 2 ∧ (∀ x, a ≤ |x| → 0 ≤ f x) ∧
      ∀ x, b ≤ |x| → 0 ≤ fourierRe f x := by
  set p := signRadius f
  set q := signRadius ((1 : ℝ) • fourierRe f)
  have hp : 0 ≤ p := minimizer_signRadius_nonneg _
  have hq : 0 ≤ q := minimizer_signRadius_nonneg _
  have hpq : p * q < T ^ 2 := (Real.sqrt_lt' hT).1 hlt
  set δ := min 1 ((T ^ 2 - p * q) / (2 * (p + q + 1)))
  have hδ : 0 < δ := lt_min one_pos (div_pos (sub_pos.2 hpq) (by positivity))
  have hδ2 : δ * (2 * (p + q + 1)) ≤ T ^ 2 - p * q :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨a, ha0, hap, ha⟩ := minimizer_exists_mem_lt hf.eventuallyNonneg hδ
  obtain ⟨b, hb0, hbq, hb⟩ := minimizer_exists_mem_lt hf.eventuallyNonneg_fourier hδ
  refine ⟨a, b, ha0, hb0, ?_, ha, fun x hx ↦ by simpa using hb x hx⟩
  linarith [mul_le_mul hap.le hbq.le hb0.le (add_nonneg hp hδ.le),
    mul_le_mul_of_nonneg_left (min_le_left 1 _ : δ ≤ 1) hδ.le]

/-- From `f` with both tails nonnegative on `|x| ≥ ρ`, the normalized self-dual `f + f̂`. -/
lemma minimizer_exists_cand_of_reg {f : ℝ → ℝ} (hf : MinimizerReg f) {ρ : ℝ}
    (ht : ∀ x, ρ ≤ |x| → 0 ≤ f x) (htF : ∀ x, ρ ≤ |x| → 0 ≤ fourierRe f x)
    (h0 : f 0 ≤ 0) (hF0 : fourierRe f 0 ≤ 0) (hne : ∃ x, f x ≠ 0) :
    ∃ g, MinimizerCand ρ g := by
  have hFR := hf.fourierRe_reg
  have hge : ∀ x, (f + fourierRe f) (-x) = (f + fourierRe f) x := fun x ↦ by
    simp [hf.even, hFR.even]
  have hgi : Integrable (f + fourierRe f) := hf.int.add hFR.int
  have hgne : ∃ x, f x + fourierRe f x ≠ 0 := by
    by_contra! hall
    obtain ⟨x, hx⟩ := hne
    refine hx (eq_zero_of_compact_support_fourier (X := ρ) hf.cont (fun y hy ↦ ?_)
      (fun ξ hξ ↦ ?_) x)
    · linarith [hall y, ht y hy, htF y hy]
    · rw [minimizer_fourierC_eq hf.even hf.int ξ, Complex.ofReal_eq_zero]
      linarith [hall ξ, ht ξ hξ, htF ξ hξ]
  exact ⟨_, minimizer_normalize (hf.cont.add hFR.cont) hge hgi hf.fourierC_add
    ((minimizer_integral_of_selfDual hge hgi hf.fourierC_add).trans_le (add_nonpos h0 hF0))
    (fun x hx ↦ add_nonneg (ht x hx) (htF x hx)) hgne⟩

/-- **Self-dual near-minimizers**: for every `ε > 0` there is an `L¹`-normalized self-dual
function with `∫ g ≤ 0`, nonnegative on `|x| ≥ A₊(1) + ε`. -/
lemma minimizer_exists_cand (hne : ∃ f : ℝ → ℝ, Admissible 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, MinimizerCand (signConst 1 + ε) g := by
  have hT : 0 < signConst 1 + ε := add_pos_of_nonneg_of_pos (signConst_nonneg 1) hε
  obtain ⟨_, ⟨f, hf : Admissible 1 f, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos
    (Set.Nonempty.image (s := {f | Admissible 1 f})
      (fun f ↦ √(signRadius f * signRadius ((1 : ℝ) • fourierRe f))) hne) hε
  obtain ⟨a, b, ha, hb, hab, hta, htb⟩ := minimizer_exists_radii hf hT hlt
  set ρ := √(a * b)
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (mul_pos ha hb)
  set c := a / ρ with hc
  have hc0 : 0 < c := div_pos ha hρ0
  have hcρ : c * ρ = a := div_mul_cancel₀ a hρ0.ne'
  have hρc : ρ = c * b := by
    rw [hc, div_mul_eq_mul_div, eq_div_iff hρ0.ne', Real.mul_self_sqrt (mul_pos ha hb).le]
  obtain ⟨g, hg⟩ := minimizer_exists_cand_of_reg
    (MinimizerReg.dilate ⟨hf.continuous, hf.even, hf.integrable, hf.integrable_fourier.ofReal.congr
      (.of_forall fun ξ ↦ (minimizer_fourierC_eq hf.even hf.integrable ξ).symm)⟩ hc0)
    (ρ := ρ) (fun x hx ↦ hta _ (by rw [abs_mul, abs_of_pos hc0, ← hcρ]; gcongr))
    (fun x hx ↦ (mul_nonneg (inv_nonneg.2 hc0.le) (htb _ (by
      rwa [abs_div, abs_of_pos hc0, le_div_iff₀ hc0, mul_comm, ← hρc]))).trans_eq
      (minimizer_fourierRe_dilate f hc0 x).symm)
    (by simpa using hf.origin)
    ((minimizer_fourierRe_dilate f hc0 0).trans_le (mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.2 hc0.le) (by simpa using hf.fourier_zero_nonpos)))
    ((Function.ne_iff.1 hf.ne_zero).imp' (· / c) fun x hx ↦ by
      simpa [mul_div_cancel₀ x hc0.ne'] using hx)
  exact ⟨g, hg.mono ((Real.sqrt_lt' hT).2 hab).le⟩

/-! ### Weak limits of near-minimizers -/

/-- A sequence of normalized self-dual functions, nonnegative on `|x| ≥ A + 1/(l+1)`. -/
structure MinimizerSeq (A : ℝ) (u : ℕ → ℝ → ℝ) : Prop where
  cand : ∀ l : ℕ, MinimizerCand (A + 1 / (l + 1)) (u l)

section Limit

variable {A : ℝ} {u : ℕ → ℝ → ℝ} {F : ℝ → ℝ}

lemma MinimizerSeq.eventually_tail (hu : MinimizerSeq A u) {R : ℝ} (hR : A < R) :
    ∀ᶠ l in atTop, ∀ x, R ≤ |x| → 0 ≤ u l x :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (sub_pos.2 hR))).mono
    fun l hl x hx ↦ (hu.cand l).tail x (by linarith)

/-- A weak `L²` limit `F` of a minimizing sequence is integrable. (The proof shows `∫_S |F| ≤ 1`
for every set `S` of finite measure.) -/
lemma MinimizerSeq.integrable_of_weakTo (hu : MinimizerSeq A u) (hF : MemLp F 2)
    (hw : WeakTo u F) : Integrable F := by
  refine integrable_of_forall_fin_meas_le 1 ENNReal.one_lt_top hF.aestronglyMeasurable
    fun S hS hSfin ↦ ?_
  set σ : ℝ → ℝ := fun x ↦ F x / |F x|
  have hσ : ∀ x, F x * σ x = |F x| := fun x ↦
    (mul_div_assoc' _ _ _).trans <| by rw [← abs_mul_abs_self, mul_self_div_self]
  have hsgb : ∀ x, |σ x| ≤ 1 := fun x ↦ by simp [σ, abs_div, div_self_le_one]
  have hg : MemLp (S.indicator σ) 2 := memLp_two_of_bound_of_finite hS hSfin
    (hF.aemeasurable.div hF.aemeasurable.abs).aestronglyMeasurable hsgb
  have hle := le_of_tendsto' (hw _ hg) fun l ↦
    (integral_mono ((hu.cand l).memLp_two.integrable_mul hg) (hu.cand l).int.abs fun x ↦
      (le_abs_self _).trans <| (abs_mul _ _).trans_le <| mul_le_of_le_one_right (abs_nonneg _)
        ((norm_indicator_le_norm_self σ x).trans (hsgb x))).trans_eq (hu.cand l).integral_abs
  simp_rw [← Set.indicator_mul_right, hσ, integral_indicator hS] at hle
  have := isFiniteMeasure_restrict.2 hSfin
  rw [← ofReal_integral_norm_eq_lintegral_eNorm ((hF.restrict S).integrable one_le_two)]
  exact ENNReal.ofReal_le_one.2 hle

/-- A weak limit `F` is nonnegative almost everywhere on `|x| > R`, for every `R > A`. -/
lemma MinimizerSeq.ae_nonneg_of_weakTo (hu : MinimizerSeq A u) (hF : MemLp F 2)
    (hw : WeakTo u F) {R : ℝ} (hR : A < R) : ∀ᵐ x, R < |x| → 0 ≤ F x := by
  set S : Set ℝ := {x | R < |x|}
  have hg : MemLp (S.indicator fun x ↦ min (F x) 0) 2 :=
    hF.of_le ((hF.aestronglyMeasurable.inf aestronglyMeasurable_const).indicator
      (measurableSet_lt measurable_const continuous_abs.measurable))
      (.of_forall fun x ↦ (norm_indicator_le_norm_self _ x).trans <| by
        rcases le_total (F x) 0 with h | h <;> simp [h])
  have hnn : ∀ x, 0 ≤ F x * S.indicator (fun x ↦ min (F x) 0) x := fun x ↦ by
    rw [← Set.indicator_mul_right]
    exact Set.indicator_apply_nonneg fun _ ↦ by
      rcases le_total (F x) 0 with h | h <;> simp [h, mul_self_nonneg]
  have hzero := (integral_eq_zero_iff_of_nonneg hnn (hF.integrable_mul hg)).1 <|
    le_antisymm (le_of_tendsto (hw _ hg) <| (hu.eventually_tail hR).mono fun l hl ↦
      MeasureTheory.integral_nonpos fun x ↦ by
        rw [← Set.indicator_mul_right]
        exact Set.indicator_apply_nonpos fun hx ↦
          mul_nonpos_of_nonneg_of_nonpos (hl x hx.le) (min_le_right _ _))
    (integral_nonneg hnn)
  filter_upwards [hzero] with x hx hRx
  by_contra! hneg
  simp [S, hRx, min_eq_left hneg.le, hneg.ne] at hx

/-- A weak limit `F` with `F ∈ L¹` has `∫ F ≤ 0`. -/
lemma MinimizerSeq.integral_nonpos_of_weakTo (hu : MinimizerSeq A u) (hFi : Integrable F)
    (hw : WeakTo u F) : ∫ x, F x ≤ 0 := by
  refine le_of_tendsto (intervalIntegral_tendsto_integral hFi tendsto_neg_atTop_atBot tendsto_id)
    ((eventually_ge_atTop (max (A + 1) 0)).mono fun B hB ↦ ?_)
  have hg := memLp_indicator_Icc_one B
  have hle := le_of_tendsto (hw _ hg) <| (hu.eventually_tail (R := B) (by grind)).mono fun l hl ↦
    (integral_mono ((hu.cand l).memLp_two.integrable_mul hg) (hu.cand l).int fun x ↦ by
      by_cases hx : x ∈ Set.Icc (-B) B
      · simp [hx]
      · simpa [hx] using hl x (by grind [abs_le])).trans (hu.cand l).integral_nonpos
  simp_rw [← Set.indicator_mul_right, mul_one, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by grind : -B ≤ B)] at hle
  exact hle

/-- The weak Fourier identity `∫ F ĝ = ∫ F g` for a weak limit `F` and a smooth compactly
supported `g`: for the self-dual `u_l`, `∫ u_l ĝ = ∫ û_l g = ∫ u_l g` exactly. -/
lemma MinimizerSeq.integral_mul_cosTransform_of_weakTo (hu : MinimizerSeq A u)
    (hw : WeakTo u F) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ y, F y * cosTransform g y = ∫ y, F y * g y := by
  have hgn : ContDiff ℝ ∞ (fun x ↦ g (-x)) := hg.comp contDiff_neg
  have hgnc : HasCompactSupport (fun x ↦ g (-x)) := hgc.comp_homeomorph (Homeomorph.neg ℝ)
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  set ge : ℝ → ℝ := fun x ↦ 1 / 2 * (g x + g (-x)) with hge
  have hcos_eq : cosTransform g = cosTransform ge := funext fun y ↦ by
    have hi : ∀ f : ℝ → ℝ, Integrable f → Integrable fun x ↦ f x * Real.cos (2 * π * x * y) :=
      fun f hf ↦ hf.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x ↦ Real.abs_cos_le_one _)
    have h := integral_neg_eq_self (fun x ↦ g x * Real.cos (2 * π * x * y)) volume
    simp only [mul_neg, neg_mul, Real.cos_neg] at h
    simp only [cosTransform, hge, mul_assoc (1 / 2 : ℝ), integral_const_mul, add_mul, h,
      integral_add (hi g hgi) (hi _ (hgn.continuous.integrable_of_hasCompactSupport hgnc))]
    ring
  have hP :=
    goodPair_of_smooth (φ := ge) (contDiff_const.mul (hg.add hgn)) (hgc.add hgnc).mul_left
      fun x ↦ by simp only [hge, neg_neg]; ring
  obtain ⟨C, hC⟩ := hP.decay_right
  refine tendsto_nhds_unique ((hw _ (hcos_eq ▸ memLp_two_of_decay hP.continuous_right hC)).congr
    fun l ↦ ?_) (hw _ (hg.continuous.memLp_of_hasCompactSupport hgc))
  rw [integral_mul_cosTransform_comm (hu.cand l).int hgi]
  simp [(hu.cand l).cosTransform_eq, mul_comm]

/-- The truncated cosine transforms `ξ ↦ ∫_{-B}^{B} v(x) cos(2πxξ) dx` of an `L¹`-normalized `v`
are `2πB`-Lipschitz. -/
private lemma MinimizerSeq.not_ae_eq_zero_of_weakTo_aux {v : ℝ → ℝ} (hv : Integrable v)
    (hv1 : ∫ x, |v x| = 1) {B : ℝ} (hB : 0 ≤ B) (ξ η : ℝ) :
    |(∫ x in Set.Icc (-B) B, v x * Real.cos (2 * π * x * ξ)) -
      ∫ x in Set.Icc (-B) B, v x * Real.cos (2 * π * x * η)| ≤ 2 * π * B * |ξ - η| := by
  have hi : ∀ ζ, Integrable fun x ↦ v x * Real.cos (2 * π * x * ζ) := fun ζ ↦
    hv.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x ↦ Real.abs_cos_le_one _)
  rw [← integral_sub (hi ξ).integrableOn (hi η).integrableOn]
  refine (norm_integral_le_of_norm_le (G := ℝ) (hv.abs.integrableOn.mul_const (2 * π * B * |ξ - η|))
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_)).trans ?_
  · rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans ?_) (abs_nonneg _)
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    gcongr
    exact abs_le.2 hx
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left (by positivity) <| (setIntegral_le_integral hv.abs
      (.of_forall fun x ↦ abs_nonneg _)).trans_eq hv1

/-- **The weak limit is nonzero**: otherwise the mass of `u_l` would concentrate on a bounded
interval `S`, where `u_l = û_l` tends to zero uniformly. -/
lemma MinimizerSeq.not_ae_eq_zero_of_weakTo (hu : MinimizerSeq A u) (hw : WeakTo u F) :
    ¬ (F =ᵐ[volume] 0) := by
  intro hF0
  have hui : ∀ l, Integrable (u l) := fun l ↦ (hu.cand l).int
  have hw0 : ∀ g : ℝ → ℝ, MemLp g 2 → Tendsto (fun l ↦ ∫ x, u l x * g x) atTop (𝓝 0) :=
    fun g hg ↦ integral_eq_zero_of_ae (f := fun x ↦ F x * g x)
      (hF0.mono fun x hx ↦ by simp [hx]) ▸ hw g hg
  set B := |A| + 1
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (abs_nonneg A)
  set S := Set.Icc (-B) B with hSdef
  have hSm : MeasurableSet S := measurableSet_Icc
  -- the exterior mass `e_l = ∫_{Sᶜ} |u_l|`, eventually `= ∫_{Sᶜ} u_l ≤ -∫_S u_l`, tends to `0`
  set e : ℕ → ℝ := fun l ↦ ∫ x in Sᶜ, |u l x|
  have he : Tendsto e atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun l ↦ -∫ x in S, u l x)
      (.of_forall fun l ↦ setIntegral_nonneg hSm.compl fun x _ ↦ abs_nonneg _)
      ((hu.eventually_tail ((le_abs_self A).trans_lt (lt_add_one _))).mono fun l hl ↦ ?_)
      (by simpa [← hSdef, integral_mul_indicator hSm] using (hw0 _ (memLp_indicator_Icc_one B)).neg)
    have : e l = ∫ x in Sᶜ, u l x := setIntegral_congr_fun hSm.compl fun x hx ↦
      abs_of_nonneg (hl x (not_le.1 (abs_le.not.2 hx)).le)
    linarith [integral_add_compl hSm (hui l), (hu.cand l).integral_nonpos]
  -- `b_l(ξ) = ∫_S u_l(x) cos(2πxξ) → 0` pointwise, uniformly Lipschitz in `ξ`
  set b : ℕ → ℝ → ℝ := fun l ξ ↦ ∫ x in S, u l x * Real.cos (2 * π * x * ξ)
  have hi : ∀ l ζ, Integrable fun x ↦ u l x * Real.cos (2 * π * x * ζ) := fun l ζ ↦
    (hui l).mul_bdd (c := 1) (by fun_prop) (.of_forall fun x ↦ Real.abs_cos_le_one _)
  have hb : ∀ ξ, Tendsto (fun l ↦ b l ξ) atTop (𝓝 0) := fun ξ ↦ by
    simpa [integral_mul_indicator hSm] using hw0 _ (memLp_two_of_bound_of_finite hSm
      measure_Icc_lt_top.ne (by fun_prop) fun x ↦ Real.abs_cos_le_one (2 * π * x * ξ))
  have hblip : ∀ l ξ η, |b l ξ - b l η| ≤ 2 * π * B * |ξ - η| := fun l ξ η ↦
    MinimizerSeq.not_ae_eq_zero_of_weakTo_aux (hui l) (hu.cand l).integral_abs (by positivity) ξ η
  set ε := 1 / (4 * B + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨l, hl1, hl2⟩ := ((eventually_forall_abs_le_of_lipschitz (by positivity) hblip hb
    (isCompact_Icc (a := -B) (b := B)) hε).and (he.eventually (gt_mem_nhds hε))).exists
  -- pointwise bound `|u_l(ξ)| = |û_l(ξ)| ≤ |b_l(ξ)| + e_l`
  have hcos : ∀ ξ, |∫ x, u l x * Real.cos (2 * π * x * ξ)| ≤ |b l ξ| + e l := fun ξ ↦ by
    rw [← integral_add_compl hSm (hi l ξ)]
    refine (abs_add_le _ _).trans (add_le_add_right (norm_integral_le_of_norm_le (G := ℝ)
      (hui l).abs.integrableOn (.of_forall fun x ↦ ?_)) _)
    rw [norm_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hpt : ∀ ξ ∈ S, |u l ξ| ≤ ε + ε := fun ξ hξ ↦
    (hu.cand l).cosTransform_eq ξ ▸ (hcos ξ).trans (add_le_add (hl1 ξ hξ) hl2.le)
  have hSint : ∫ x in S, |u l x| ≤ (ε + ε) * (2 * B) := by
    have := (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun x ↦ |u l x|) measure_Icc_lt_top fun x hx ↦ (abs_abs (u l x)).trans_le (hpt x hx))
    rwa [Real.volume_real_Icc_of_le (by linarith), sub_neg_eq_add, ← two_mul B] at this
  have htotal : (∫ x in S, |u l x|) + e l = 1 :=
    (integral_add_compl hSm (hui l).abs).trans (hu.cand l).integral_abs
  have hεB : (4 * B + 1) * ε = 1 := mul_one_div_cancel (by positivity)
  linarith

end Limit

/-- A weak limit `F₀` that satisfies `∫ F₀ ψ̂ = ∫ F₀ ψ` for all smooth compactly supported `ψ`
equals its cosine transform almost everywhere. -/
private lemma exists_minimizer_aux {F₀ : ℝ → ℝ} (hFi : Integrable F₀)
    (hw : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ y, F₀ y * cosTransform ψ y = ∫ y, F₀ y * ψ y) :
    cosTransform F₀ =ᵐ[volume] F₀ := by
  have hFcont := minimizer_continuous_cosTransform hFi
  filter_upwards [ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hFcont.locallyIntegrable.sub hFi.locallyIntegrable) fun ψ hψ hψc ↦ by
      simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
      rw [integral_sub (f := fun x ↦ ψ x * cosTransform F₀ x) (g := fun x ↦ ψ x * F₀ x)
        ((hψ.continuous.mul hFcont).integrable_of_hasCompactSupport hψc.mul_right)
        (hFi.mul_of_top_right (hψ.continuous.memLp_of_hasCompactSupport hψc)), sub_eq_zero]
      simp_rw [integral_mul_cosTransform_comm (hψ.continuous.integrable_of_hasCompactSupport hψc)
        hFi, hw ψ hψ hψc, mul_comm]] with x hx
  simpa [sub_eq_zero] using hx

/-- A continuous `F` that is nonnegative almost everywhere on `|x| > R` for every `R > A` is
nonnegative on `|x| ≥ A`. -/
private lemma exists_minimizer_aux₂ {F : ℝ → ℝ} (hF : Continuous F) {A : ℝ}
    (hnn : ∀ R, A < R → ∀ᵐ x, R < |x| → 0 ≤ F x) (x : ℝ) (hx : A ≤ |x|) : 0 ≤ F x := by
  have hpos : ∀ x, A < |x| → 0 ≤ F x := fun x hx ↦ by
    obtain ⟨R, hAR, hRx⟩ := exists_between hx
    have hempty : {y : ℝ | R < |y|} ∩ {y | F y < 0} = ∅ := IsOpen.eq_empty_of_measure_zero
      ((isOpen_lt continuous_const continuous_abs).inter (isOpen_lt hF continuous_const))
      (μ := volume) <| measure_eq_zero_iff_ae_notMem.2 <| (hnn R hAR).mono
        fun y hy ⟨hyR, hyF⟩ ↦ not_lt.2 (hy hyR) hyF
    exact not_lt.1 fun hneg ↦ Set.eq_empty_iff_forall_notMem.1 hempty x ⟨hRx, hneg⟩
  rcases le_or_gt 0 x with h0 | h0
  · exact ge_of_tendsto (hF.continuousWithinAt (s := Set.Ioi x)).tendsto
      (eventually_nhdsWithin_of_forall fun y hy ↦ hpos y <|
        hx.trans_lt ((abs_of_nonneg h0).trans_lt (hy.trans_le (le_abs_self y))))
  · exact ge_of_tendsto (hF.continuousWithinAt (s := Set.Iio x)).tendsto
      (eventually_nhdsWithin_of_forall fun y hy ↦ hpos y <|
        hx.trans_lt ((abs_of_neg h0).trans_lt ((neg_lt_neg hy).trans_le (neg_le_abs y))))

set_option doc.verso true in
/-- *Existence of a minimizer*, a result of §3 of Gonçalves–Oliveira e Silva–Steinerberger 2017,
cited in Step 1 of §2.1 of Gonçalves–Oliveira e Silva–Ramos 2021; not a result of the manuscript. If
$`\mathscr A_+(1)` is nonempty, there is an $`F \in \mathscr A_+(1)` with $`\hat F = F` and
$`\int |F| = 1` that is nonnegative on $`|x| \ge \mathrm A_+(1)`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.minimizer" (autoDeps := true)]
theorem exists_minimizer (hne : ∃ f : ℝ → ℝ, Admissible 1 f) :
    ∃ F : ℝ → ℝ, Admissible 1 F ∧ (∀ ξ, 𝓕 (fun x ↦ (F x : ℂ)) ξ = F ξ) ∧
      (∀ x : ℝ, signConst 1 ≤ |x| → 0 ≤ F x) ∧ ∫ x, |F x| = 1 := by
  set A := signConst 1
  choose g hg using fun n : ℕ ↦ minimizer_exists_cand hne (ε := 1 / (n + 1)) (by positivity)
  set U : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun l ↦ (hg l).memLp_two.toLp _ with hU
  have hUnorm : ∀ l, ‖U l‖ ≤ 1 := fun l ↦ (sq_le_one_iff₀ (norm_nonneg _)).1 <| by
    rw [← real_inner_self_eq_norm_sq, hU, inner_toLp_toLp]
    exact (hg l).integral_mul_self_le
  obtain ⟨F₀, φ, hφ, hlim⟩ :=
    InnerProductSpace.exists_tendsto_inner_subseq_of_norm_le (𝕜 := ℝ) hUnorm
  set F0 : ℝ → ℝ := ⇑F₀
  have hF0 : MemLp F0 2 := Lp.memLp F₀
  set u := g ∘ φ
  have hu : MinimizerSeq A u := ⟨fun l ↦ (hg (φ l)).mono <| by gcongr; exact hφ.le_apply⟩
  have hw : WeakTo u F0 := fun h hh ↦ by
    have h' := (hlim (hh.toLp h)).congr fun l ↦ inner_toLp_toLp _ _
    rw [inner_toLp] at h'
    exact h'
  have hFi : Integrable F0 := hu.integrable_of_weakTo hF0 hw
  -- the continuous representative `F = F̂₀`, equal to `F₀` almost everywhere
  set F : ℝ → ℝ := cosTransform F0
  have hFcont : Continuous F := minimizer_continuous_cosTransform hFi
  have hae : F =ᵐ[volume] F0 :=
    exists_minimizer_aux hFi fun ψ ↦ hu.integral_mul_cosTransform_of_weakTo hw
  have hFeven : ∀ x, F (-x) = F x := minimizer_cosTransform_neg F0
  have hFint : Integrable F := hFi.congr hae.symm
  have hFF : ∀ ξ, 𝓕 (fun x ↦ (F x : ℂ)) ξ = F ξ := fun ξ ↦ by
    rw [fourierC_eq_cosTransform hFeven hFint]
    exact congrArg _ (integral_congr_ae (hae.mono fun x hx ↦ by simp only [hx]))
  have hcF := minimizer_normalize hFcont hFeven hFint hFF
    ((integral_congr_ae hae).trans_le (hu.integral_nonpos_of_weakTo hFi hw))
    (exists_minimizer_aux₂ hFcont fun R hR ↦ (hae.and (hu.ae_nonneg_of_weakTo hF0 hw hR)).mono
      fun x hx hRx ↦ hx.1 ▸ hx.2 hRx)
    (not_forall.1 fun hall ↦ hu.not_ae_eq_zero_of_weakTo hw (hae.symm.trans (.of_forall hall)))
  exact ⟨_, hcF.admissible, hcF.self_dual, hcF.tail, hcF.integral_abs⟩

end SignUncertainty
