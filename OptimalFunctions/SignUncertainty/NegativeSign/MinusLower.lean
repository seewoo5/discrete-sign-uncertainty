import OptimalFunctions.SignUncertainty.LowerBound.WeakFourier
/-!
# The smoothed Poisson argument: `r(f) r(-f̂) < 1` forces compact support

Let `f ∈ 𝒜₋(1)` with `r(f) r(-f̂) < 1`, and choose `ρ₁ > r(f)`, `ρ₂ > r(-f̂)` with `ρ₁ρ₂ < 1`
and `ρ₁ < λ < 1/ρ₂`. Every nonzero point of `λℤ` lies where `f ≥ 0`, and every nonzero point
of `λ⁻¹ℤ` lies where `f̂ ≤ 0`.

Let `K_ε(x) = K(x/ε)/ε` for a kernel `K ≥ 0` supported in `[-1, 1]` with `∫ K = 1` and
`K̂ = κ ≥ 0`. Poisson summation for `K_ε` on `λℤ`, integrated against `f`, gives

`∑_{|n| ≤ M} ∫ f(y) K_ε(y - λn) dy ≤ λ⁻¹ ∑_{|k| ≤ L} κ(εk/λ) f̂(k/λ)`

for `ε < λ - ρ₁`: the dropped terms are `≥ 0` on the left and `≤ 0` on the right. As `ε → 0`,
`0 ≤ f(0) + ∑_{0 < |n| ≤ M} f(λn) ≤ λ⁻¹ (f̂(0) + ∑_{0 < |k| ≤ L} f̂(k/λ)) ≤ 0`, so
`f(λn) = 0` and `f̂(k/λ) = 0`. Letting `λ` range over `(ρ₁, 1/ρ₂)`, `f` and `f̂` vanish near
infinity. This is the first part of the proof of `A₋(1) ≥ 1`, which the manuscript cites from
§1.1 of Gonçalves, Oliveira e Silva and Ramos, *New sign uncertainty principles*.
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform

namespace Research.SignUncertainty

/-- A kernel `K ≥ 0` supported in `[-1, 1]` with `∫ K = 1`, whose Fourier transform `κ` is
nonnegative, continuous, and `O((1+ξ²)⁻¹)`. -/
structure GoodKernel (K κ : ℝ → ℝ) : Prop where
  /-- `K` is continuous. -/
  continuous : Continuous K
  /-- `K` is even. -/
  even : ∀ x, K (-x) = K x
  /-- `K ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ K x
  /-- `K` vanishes on `|x| ≥ 1`. -/
  support : ∀ x, 1 ≤ |x| → K x = 0
  /-- `∫ K = 1`. -/
  integral : ∫ x, K x = 1
  /-- `K̂ = κ`. -/
  fourier : ∀ ξ, 𝓕 (fun x => (K x : ℂ)) ξ = κ ξ
  /-- `κ ≥ 0`. -/
  fourier_nonneg : ∀ ξ, 0 ≤ κ ξ
  /-- `κ` is continuous. -/
  fourier_continuous : Continuous κ
  /-- `|κ(ξ)| ≤ C/(1+ξ²)` for some `C`. -/
  fourier_decay : ∃ C, Decay κ C

open Filter Topology

/-! ### The kernel and its rescalings `K_ε(x) = ε⁻¹ K(x/ε)` -/

section Kernel

variable {K κ : ℝ → ℝ}

/-- `K` is integrable, since `∫ K = 1 ≠ 0`. -/
lemma GoodKernel.integrable (hK : GoodKernel K κ) : Integrable K :=
  .of_integral_ne_zero <| hK.integral ▸ one_ne_zero

lemma GoodKernel.hasCompactSupport (hK : GoodKernel K κ) : HasCompactSupport K :=
  .intro (isCompact_Icc (a := -1) (b := 1)) fun x hx =>
    hK.support x <| not_lt.1 fun h => hx <| abs_le.1 h.le

lemma GoodKernel.exists_bound (hK : GoodKernel K κ) : ∃ B, ∀ x, |K x| ≤ B :=
  hK.continuous.bounded_above_of_compact_support hK.hasCompactSupport

/-- A bounded function supported in `[-1, 1]` decays like `(1+x²)⁻¹`. -/
lemma GoodKernel.decay (hK : GoodKernel K κ) : ∃ C, Decay K C := by
  obtain ⟨B, hB⟩ := hK.exists_bound
  refine ⟨2 * B, fun x => (le_div_iff₀ (by positivity)).2 ?_⟩
  rcases le_or_gt 1 |x| with hx | hx
  · simpa [hK.support x hx] using (abs_nonneg _).trans (hB 0)
  · nlinarith [hB x, abs_nonneg (K x), (sq_le_one_iff_abs_le_one x).2 hx.le]

/-- `κ(0) = ∫ K = 1`. -/
lemma GoodKernel.kappa_zero (hK : GoodKernel K κ) : κ 0 = 1 := by
  simpa [fourierC_eq_cosTransform hK.even hK.integrable, cosTransform, hK.integral] using
    (hK.fourier 0).symm

lemma GoodKernel.summable_kappa (hK : GoodKernel K κ) {b : ℝ} (hb : b ≠ 0) :
    Summable fun k : ℤ => κ (b * k) := by
  obtain ⟨C, hC⟩ := hK.fourier_decay
  exact summable_int_of_isBigO (f := fun t : ℝ => κ (b * t))
    (isBigO_rpow_of_le (a := 0) hb fun t => by simpa using hC (b * t))

/-- `∫ ε⁻¹ K((y + c)/ε) dy = 1`. -/
lemma GoodKernel.integral_scaled (hK : GoodKernel K κ) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∫ y, ε⁻¹ * K ((y + c) / ε) = 1 := by
  simp [integral_const_mul, integral_add_right_eq_self (fun y => K (y / ε)),
    Measure.integral_comp_div (fun y => K y), hK.integral, abs_of_pos hε, hε.ne']

lemma GoodKernel.integrable_scaled (hK : GoodKernel K κ) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    Integrable fun y => ε⁻¹ * K ((y + c) / ε) :=
  ((hK.integrable.comp_div hε.ne').comp_add_right c).const_mul _

lemma GoodKernel.integrable_mul_scaled (hK : GoodKernel K κ) {f : ℝ → ℝ} (hfi : Integrable f)
    {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    Integrable fun y => f y * (ε⁻¹ * K ((y + c) / ε)) := by
  obtain ⟨B, hB⟩ := hK.exists_bound
  have hc := hK.continuous
  exact hfi.mul_bdd (c := ε⁻¹ * B) (by fun_prop) (.of_forall fun y => by
    simpa [abs_of_pos hε] using mul_le_mul_of_nonneg_left (hB ((y + c) / ε)) (inv_pos.2 hε).le)

/-- **Approximate identity.** `∫ f(y) K_ε(y + c) dy → f(-c)` as `ε → 0⁺`. -/
lemma GoodKernel.tendsto_integral_mul (hK : GoodKernel K κ) {f : ℝ → ℝ} (hf : Continuous f)
    (hfi : Integrable f) (c : ℝ) :
    Tendsto (fun ε => ∫ y, f y * (ε⁻¹ * K ((y + c) / ε))) (𝓝[>] 0) (𝓝 (f (-c))) :=
  ((tendsto_integral_comp_smul_smul_of_integrable' hK.nonneg hK.integral
    (Metric.cobounded_eq_cocompact (α := ℝ) ▸ hK.hasCompactSupport.mul_left.is_zero_at_infty)
    hfi hf.continuousAt).comp tendsto_inv_nhdsGT_zero).congr fun ε =>
    integral_congr_ae (.of_forall fun y => by
      simp [show ε⁻¹ * (-c - y) = -((y + c) / ε) by ring, hK.even, mul_comm])

end Kernel

/-! ### Poisson summation for the rescaled kernel -/

section Poisson

variable {K κ : ℝ → ℝ}

/-- Poisson summation for `K(· a)` on `ℤ`, in real (cosine) form. -/
lemma GoodKernel.poisson (hK : GoodKernel K κ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable (fun n : ℤ => K ((x + n) * a)) ∧
      ∑' n : ℤ, K ((x + n) * a) = ∑' n : ℤ, a⁻¹ * κ (n / a) * Real.cos (2 * π * n * x) := by
  obtain ⟨C, hC⟩ := hK.decay
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℂ, G = fun t => (K (t * a) : ℂ) := ⟨_, rfl⟩
  have hGc : Continuous G :=
    hGdef ▸ Complex.continuous_ofReal.comp (hK.continuous.comp (continuous_mul_const a))
  have hGO : G =O[cocompact ℝ] fun t => |t| ^ (-2 : ℝ) :=
    isBigO_rpow_of_le (a := 0) ha.ne' fun t => by simpa [hGdef, mul_comm a t] using hC (t * a)
  have hFG : ∀ w : ℝ, 𝓕 G w = ((a⁻¹ * κ (w / a) : ℝ) : ℂ) := fun w => by
    rw [hGdef, Real.fourier_comp_mul_right (fun t => (K t : ℂ)) ha.ne', abs_of_pos (inv_pos.2 ha),
      Complex.real_smul, Complex.ofReal_mul, ← hK.fourier]
  have hFs : Summable fun n : ℤ => 𝓕 G n := by
    simp_rw [hFG, div_eq_inv_mul]
    exact Complex.summable_ofReal.2 ((hK.summable_kappa (inv_ne_zero ha.ne')).mul_left a⁻¹)
  have hexp : ∀ n : ℤ, _root_.fourier n (x : UnitAddCircle) =
      Complex.exp (↑(2 * π * n * x) * Complex.I) := fun n => by
    rw [fourier_coe_apply]; congr 1; push_cast; ring
  have hsumF : Summable fun n : ℤ => 𝓕 G n * _root_.fourier n (x : UnitAddCircle) :=
    hFs.norm.of_norm_bounded fun n => by rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨summable_int_of_isBigO (f := fun t : ℝ => K ((x + t) * a))
    (isBigO_rpow_of_le (C := C) (a := x * a) ha.ne' fun t =>
      (show (x + t) * a = x * a + a * t by ring) ▸ hC _), ?_⟩
  have h1 : (∑' n : ℤ, G (x + n)).re = ∑' n : ℤ, K ((x + n) * a) := by
    simp [hGdef, ← Complex.ofReal_tsum]
  rw [← h1, Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hGc one_lt_two hGO hFs x,
    Complex.re_tsum hsumF]
  exact tsum_congr fun n => by rw [hFG, hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Poisson summation for `K_ε` on `λℤ`:
`∑ₙ K_ε(y + nλ) = λ⁻¹ ∑ₖ κ(εk/λ) cos(2πyk/λ)`. -/
lemma GoodKernel.poisson_scaled (hK : GoodKernel K κ) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (y : ℝ) :
    Summable (fun n : ℤ => ε⁻¹ * K ((y + n * lam) / ε)) ∧
      ∑' n : ℤ, ε⁻¹ * K ((y + n * lam) / ε) =
        ∑' k : ℤ, lam⁻¹ * κ (ε / lam * k) * Real.cos (2 * π * y * (k / lam)) := by
  obtain ⟨hs, he⟩ := hK.poisson (div_pos hlam hε) (y / lam)
  have harg : ∀ n : ℤ, (y / lam + n) * (lam / ε) = (y + n * lam) / ε := fun n => by field_simp
  simp only [harg] at hs he
  refine ⟨hs.mul_left _, ?_⟩
  rw [tsum_mul_left, he, ← tsum_mul_left]
  exact tsum_congr fun k => by
    rw [show (k : ℝ) / (lam / ε) = ε / lam * k by field_simp]
    field_simp

end Poisson

/-! ### Integrating `f` against the periodized kernel -/

section Series

/-- A cosine series with summable nonnegative coefficients is continuous (M-test). -/
lemma continuous_cosSeries {c : ℤ → ℝ} (hc : Summable c) (hc0 : ∀ k, 0 ≤ c k) (lam : ℝ) :
    Continuous fun y : ℝ => ∑' k : ℤ, c k * Real.cos (2 * π * y * (k / lam)) :=
  continuous_tsum (fun k => by fun_prop) hc fun k y => by
    simpa [abs_of_nonneg (hc0 k)] using mul_le_of_le_one_right (hc0 k) (Real.abs_cos_le_one _)

lemma abs_cosSeries_le {c : ℤ → ℝ} (hc : Summable c) (hc0 : ∀ k, 0 ≤ c k) (lam y : ℝ) :
    |∑' k : ℤ, c k * Real.cos (2 * π * y * (k / lam))| ≤ ∑' k, c k := by
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hc.hasSum fun k => by
    simpa [abs_of_nonneg (hc0 k)] using mul_le_of_le_one_right (hc0 k) (Real.abs_cos_le_one _)

/-- Fourier side: integrating `f` against a cosine series term by term,
`∫ f(y) ∑ₖ cₖ cos(2πyk/λ) dy = ∑ₖ cₖ f̂(k/λ)`. -/
lemma integral_mul_cosSeries {f : ℝ → ℝ} (hfi : Integrable f) {c : ℤ → ℝ} (hc : Summable c)
    (hc0 : ∀ k, 0 ≤ c k) (lam : ℝ) :
    Summable (fun k : ℤ => c k * cosTransform f (k / lam)) ∧
      ∫ y, f y * ∑' k : ℤ, c k * Real.cos (2 * π * y * (k / lam)) =
        ∑' k : ℤ, c k * cosTransform f (k / lam) := by
  have hb : ∀ (k : ℤ) (y : ℝ), ‖c k * Real.cos (2 * π * y * (k / lam))‖ ≤ c k := fun k y => by
    simpa [abs_of_nonneg (hc0 k)] using mul_le_of_le_one_right (hc0 k) (Real.abs_cos_le_one _)
  have hFi : ∀ k : ℤ, Integrable fun y => f y * (c k * Real.cos (2 * π * y * (k / lam))) :=
    fun k => hfi.mul_bdd (by fun_prop) (.of_forall (hb k))
  have hsumN : Summable fun k : ℤ => ∫ y, ‖f y * (c k * Real.cos (2 * π * y * (k / lam)))‖ :=
    (hc.mul_right (∫ y, |f y|)).of_nonneg_of_le (fun k => integral_nonneg fun y => norm_nonneg _)
      fun k => by
        rw [← integral_const_mul]
        exact integral_mono_of_nonneg (.of_forall fun y => norm_nonneg _) (hfi.abs.const_mul _)
          (.of_forall fun y => (norm_mul _ _).trans_le <| (mul_comm _ _).trans_le <|
            mul_le_mul_of_nonneg_right (hb k y) (norm_nonneg _))
  have hFk : ∀ k : ℤ, ∫ y, f y * (c k * Real.cos (2 * π * y * (k / lam))) =
      c k * cosTransform f (k / lam) := fun k => by
    rw [cosTransform, ← integral_const_mul]
    congr 1 with y
    ring
  refine ⟨hsumN.of_norm_bounded fun k => hFk k ▸ norm_integral_le_integral_norm _, ?_⟩
  simp_rw [← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm hFi hsumN, tsum_congr hFk]

end Series

section Lattice

variable {K κ : ℝ → ℝ}

/-- Physical side: if `ε < λ - ρ₁` and `f ≥ 0` on `|x| ≥ ρ₁`, then the terms `n ∉ s` of
`f(y) ∑ₙ K_ε(y + nλ)` are `≥ 0` (here `0 ∈ s`), so dropping them gives a lower bound. -/
lemma GoodKernel.sum_le_integral_mul (hK : GoodKernel K κ) {f : ℝ → ℝ} (hfi : Integrable f)
    {ρ₁ : ℝ} (hρ₁ : ∀ x, ρ₁ ≤ |x| → 0 ≤ f x) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hεl : ε < lam - ρ₁) {s : Finset ℤ} (hs : (0 : ℤ) ∈ s) {Φ : ℝ → ℝ}
    (hΦi : Integrable fun y => f y * Φ y)
    (hΦ : ∀ y, Summable (fun n : ℤ => ε⁻¹ * K ((y + n * lam) / ε)) ∧
      Φ y = ∑' n : ℤ, ε⁻¹ * K ((y + n * lam) / ε)) :
    ∑ n ∈ s, ∫ y, f y * (ε⁻¹ * K ((y + n * lam) / ε)) ≤ ∫ y, f y * Φ y := by
  have hi : ∀ n : ℤ, Integrable fun y => f y * (ε⁻¹ * K ((y + n * lam) / ε)) :=
    fun n => hK.integrable_mul_scaled hfi hε _
  rw [← integral_finsetSum s fun n _ => hi n]
  refine integral_mono (integrable_finsetSum s fun n _ => hi n) hΦi fun y => ?_
  obtain ⟨hsum, hΦy⟩ := hΦ y
  simp only [hΦy, ← tsum_mul_left]
  refine (hsum.mul_left (f y)).sum_le_tsum s fun n hn => ?_
  rcases le_or_gt 1 |(y + n * lam) / ε| with hy | hy
  · rw [hK.support _ hy, mul_zero, mul_zero]
  refine mul_nonneg (hρ₁ y ?_) (mul_nonneg (inv_pos.2 hε).le (hK.nonneg _))
  rw [abs_div, abs_of_pos hε, div_lt_one hε] at hy
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    exact_mod_cast Int.one_le_abs (ne_of_mem_of_not_mem hs hn).symm
  have htri := abs_sub (y + n * lam) y
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hlam] at htri
  linarith [le_mul_of_one_le_left hlam.le hn1]

lemma fourierRe_eq_cosTransform {f : ℝ → ℝ} (hf : Admissible (-1) f) (ξ : ℝ) :
    fourierRe f ξ = cosTransform f ξ :=
  congrArg Complex.re (fourierC_eq_cosTransform hf.even hf.integrable ξ)

/-- For fixed `0 < ε < λ - ρ₁`, comparing the two evaluations of `∫ f(y) ∑ₙ K_ε(y + nλ) dy`:
`∑_{n ∈ s} ∫ f(y) K_ε(y + nλ) dy ≤ λ⁻¹ ∑_{k ∈ t} κ(εk/λ) f̂(k/λ)`. -/
lemma GoodKernel.eps_le (hK : GoodKernel K κ) {f : ℝ → ℝ} (hf : Admissible (-1) f) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : ∀ x, ρ₁ ≤ |x| → 0 ≤ f x) (hρ₂ : ∀ ξ, ρ₂ ≤ |ξ| → fourierRe f ξ ≤ 0) {lam ε : ℝ}
    (hlam : 0 < lam) (hlam2 : lam * ρ₂ < 1) (hε : 0 < ε) (hεl : ε < lam - ρ₁)
    {s t : Finset ℤ} (hs : (0 : ℤ) ∈ s) (ht : (0 : ℤ) ∈ t) :
    ∑ n ∈ s, ∫ y, f y * (ε⁻¹ * K ((y + n * lam) / ε)) ≤
      ∑ k ∈ t, lam⁻¹ * κ (ε / lam * k) * fourierRe f (k / lam) := by
  have hc : Summable fun k : ℤ => lam⁻¹ * κ (ε / lam * k) :=
    (hK.summable_kappa (div_ne_zero hε.ne' hlam.ne')).mul_left _
  have hc0 : ∀ k : ℤ, 0 ≤ lam⁻¹ * κ (ε / lam * k) :=
    fun k => mul_nonneg (inv_pos.2 hlam).le (hK.fourier_nonneg _)
  obtain ⟨hsumF, hFour⟩ := integral_mul_cosSeries hf.integrable hc hc0 lam
  simp only [← fourierRe_eq_cosTransform hf] at hsumF hFour
  have htail := hsumF.neg.sum_le_tsum t fun k hk => by
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast Int.one_le_abs (ne_of_mem_of_not_mem ht hk).symm
    exact neg_nonneg.2 <| mul_nonpos_of_nonneg_of_nonpos (hc0 k) <|
      hρ₂ _ (by rw [abs_div, abs_of_pos hlam, le_div_iff₀ hlam]; linarith)
  rw [tsum_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at htail
  exact (hK.sum_le_integral_mul hf.integrable hρ₁ hlam hε hεl hs
    (hf.integrable.mul_bdd (continuous_cosSeries hc hc0 lam).aestronglyMeasurable
      (.of_forall fun y => abs_cosSeries_le hc hc0 lam y))
    fun y => (hK.poisson_scaled hlam hε y).imp_right Eq.symm).trans (hFour.trans_le htail)

/-- Letting `ε → 0⁺`: `∑_{n ∈ s} f(-nλ) ≤ λ⁻¹ ∑_{k ∈ t} f̂(k/λ)` for `ρ₁ < λ < 1/ρ₂`. -/
lemma GoodKernel.lattice_le (hK : GoodKernel K κ) {f : ℝ → ℝ} (hf : Admissible (-1) f)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ∀ x, ρ₁ ≤ |x| → 0 ≤ f x) (hρ₂ : ∀ ξ, ρ₂ ≤ |ξ| → fourierRe f ξ ≤ 0)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : ρ₁ < lam) (hlam2 : lam * ρ₂ < 1)
    {s t : Finset ℤ} (hs : (0 : ℤ) ∈ s) (ht : (0 : ℤ) ∈ t) :
    ∑ n ∈ s, f (-(n * lam)) ≤ ∑ k ∈ t, lam⁻¹ * fourierRe f (k / lam) := by
  have hR : Tendsto (fun ε : ℝ => ∑ k ∈ t, lam⁻¹ * κ (ε / lam * k) * fourierRe f (k / lam))
      (𝓝[>] 0) (𝓝 (∑ k ∈ t, lam⁻¹ * fourierRe f (k / lam))) := by
    have := hK.fourier_continuous
    exact tendsto_nhdsWithin_of_tendsto_nhds <|
      (by fun_prop : Continuous _).tendsto' 0 _ <| by simp [hK.kappa_zero]
  exact le_of_tendsto_of_tendsto
    (tendsto_finsetSum s fun n _ => hK.tendsto_integral_mul hf.continuous hf.integrable (n * lam))
    hR <| eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.2 hlam1)) fun ε hε =>
      hK.eps_le hf hρ₁ hρ₂ hlam hlam2 hε.1 hε.2 hs ht

/-- For `ρ₁ < λ < 1/ρ₂`, `f` vanishes on `λℤ` and `f̂` vanishes on `λ⁻¹ℤ`. -/
lemma GoodKernel.vanish (hK : GoodKernel K κ) {f : ℝ → ℝ} (hf : Admissible (-1) f)
    {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁ : ∀ x, ρ₁ ≤ |x| → 0 ≤ f x)
    (hρ₂ : ∀ ξ, ρ₂ ≤ |ξ| → fourierRe f ξ ≤ 0) {lam : ℝ} (hlam1 : ρ₁ < lam)
    (hlam2 : lam * ρ₂ < 1) :
    (∀ n : ℤ, f (n * lam) = 0) ∧ ∀ k : ℤ, fourierRe f (k / lam) = 0 := by
  have hlam : 0 < lam := hρ₁0.trans hlam1
  have hpos : ∀ n : ℤ, 0 ≤ f (-(n * lam)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using (show 0 ≤ f 0 by linarith [hf.origin])
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    exact hρ₁ _ (by rw [abs_neg, abs_mul, abs_of_pos hlam]; nlinarith)
  have hneg : ∀ k : ℤ, lam⁻¹ * fourierRe f (k / lam) ≤ 0 := fun k => by
    refine mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hlam).le ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using hf.fourier_zero_nonpos
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    exact hρ₂ _ (by rw [abs_div, abs_of_pos hlam, le_div_iff₀ hlam]; linarith)
  have key : ∀ S : Finset ℤ, 0 ∈ S → (∀ n ∈ S, f (-(n * lam)) = 0) ∧
      ∀ k ∈ S, lam⁻¹ * fourierRe f (k / lam) = 0 := fun S hS => by
    have h := hK.lattice_le hf hρ₁ hρ₂ hlam hlam1 hlam2 hS hS
    have h1 := Finset.sum_nonneg fun n (_ : n ∈ S) => hpos n
    have h2 := Finset.sum_nonpos fun k (_ : k ∈ S) => hneg k
    exact ⟨(Finset.sum_eq_zero_iff_of_nonneg fun n _ => hpos n).1 (by linarith),
      (Finset.sum_eq_zero_iff_of_nonpos fun k _ => hneg k).1 (by linarith)⟩
  refine ⟨fun n => ?_, fun k => ?_⟩
  · simpa using (key {0, -n} (by simp)).1 (-n) (by simp)
  · simpa [hlam.ne'] using (key {0, k} (by simp)).2 k (by simp)

end Lattice

/-- `δ > 0` with `(a + δ)(b + δ) < 1`, given `a, b ≥ 0` and `ab < 1`. -/
lemma exists_pos_add_mul_add_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b < 1) :
    ∃ δ : ℝ, 0 < δ ∧ (a + δ) * (b + δ) < 1 := by
  refine ⟨(1 - a * b) / (a + b + 2), div_pos (by linarith) (by linarith), ?_⟩
  rw [add_div' _ _ _ (by linarith), add_div' _ _ _ (by linarith), div_mul_div_comm,
    div_lt_one (by positivity)]
  linarith [mul_pos (sub_pos.2 h) (show 0 < 2 * a + 2 * b + 3 + a * b by positivity)]

/-- Step 1: radii `ρ₁, ρ₂ > 0` with `ρ₁ρ₂ < 1`, `f ≥ 0` on `|x| ≥ ρ₁`, `f̂ ≤ 0` on `|ξ| ≥ ρ₂`. -/
lemma exists_radii {f : ℝ → ℝ} (hf : Admissible (-1) f)
    (hlt : signRadius f * signRadius (fun ξ => -1 * fourierRe f ξ) < 1) :
    ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧ ρ₁ * ρ₂ < 1 ∧ (∀ x, ρ₁ ≤ |x| → 0 ≤ f x) ∧
      ∀ ξ, ρ₂ ≤ |ξ| → fourierRe f ξ ≤ 0 := by
  have hne : ∀ g : ℝ → ℝ, EventuallyNonneg g →
      ({r : ℝ | 0 < r ∧ ∀ x : ℝ, r ≤ |x| → 0 ≤ g x}).Nonempty := fun g ⟨r, hr⟩ =>
    ⟨max r 1, lt_max_of_lt_right one_pos, fun x hx => hr x ((le_max_left _ _).trans hx)⟩
  have hnn : ∀ g : ℝ → ℝ, 0 ≤ signRadius g := fun g => Real.sInf_nonneg fun r hr => hr.1.le
  obtain ⟨δ, hδ, hδab⟩ := exists_pos_add_mul_add_lt (hnn f) (hnn _) hlt
  obtain ⟨ρ₁, ⟨hρ₁0, hρ₁⟩, hρ₁a⟩ :=
    exists_lt_of_csInf_lt (hne f hf.eventuallyNonneg) (lt_add_of_pos_right _ hδ)
  obtain ⟨ρ₂, ⟨hρ₂0, hρ₂⟩, hρ₂b⟩ :=
    exists_lt_of_csInf_lt (hne _ hf.eventuallyNonneg_fourier) (lt_add_of_pos_right _ hδ)
  exact ⟨ρ₁, ρ₂, hρ₁0, hρ₂0, (mul_lt_mul'' hρ₁a hρ₂b hρ₁0.le hρ₂0.le).trans hδab, hρ₁,
    fun ξ hξ => by linarith [hρ₂ ξ hξ]⟩

private lemma compact_support_of_mul_lt_one_aux {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hu : 0 ≤ u) (h : α + β < u * (1 - α * β)) :
    ∃ (n : ℤ) (μ : ℝ), α < μ ∧ μ * β < 1 ∧ u = n * μ := by
  have h1 := Int.lt_floor_add_one (u * β)
  have h2 := Int.floor_le (u * β)
  have hn : (0 : ℝ) < ⌊u * β⌋ + 1 := by nlinarith
  refine ⟨⌊u * β⌋ + 1, u / (⌊u * β⌋ + 1), (lt_div_iff₀ hn).2 (by nlinarith), ?_, ?_⟩
  · rwa [div_mul_eq_mul_div, div_lt_one hn]
  · push_cast; field_simp

set_option doc.verso true in
/-- *The smoothed Poisson argument.* If $`f \in \mathcal{A}_-(1)` and $`r(f)\,r(-\hat f) < 1`, then
$`f` and $`\hat f` vanish near infinity. -/
@[blueprint "cite:GoncalvesOliveiraRamos2023.minus-lower.support" (autoDeps := true)]
theorem compact_support_of_mul_lt_one {K κ : ℝ → ℝ} (hK : GoodKernel K κ) {f : ℝ → ℝ}
    (hf : Admissible (-1) f)
    (hlt : signRadius f * signRadius (fun ξ => -1 * fourierRe f ξ) < 1) :
    ∃ X : ℝ, (∀ x, X ≤ |x| → f x = 0) ∧ (∀ ξ, X ≤ |ξ| → 𝓕 (fun x => (f x : ℂ)) ξ = 0) := by
  obtain ⟨ρ₁, ρ₂, hρ₁0, hρ₂0, hρρ, hρ₁, hρ₂⟩ := exists_radii hf hlt
  have hgap : 0 < 1 - ρ₁ * ρ₂ := by linarith
  have hfabs : ∀ x, f |x| = f x := fun x => by rcases abs_choice x with h | h <;> simp [h, hf.even]
  have hFeven : ∀ ξ, fourierRe f |ξ| = fourierRe f ξ := fun ξ => by
    rcases abs_choice ξ with h | h <;> simp [h, fourierRe_eq_cosTransform hf, cosTransform]
  have hbig : ∀ u, (ρ₁ + ρ₂) / (1 - ρ₁ * ρ₂) + 1 ≤ u → ρ₁ + ρ₂ < u * (1 - ρ₁ * ρ₂) :=
    fun u hu => (div_lt_iff₀ hgap).1 (by linarith)
  refine ⟨(ρ₁ + ρ₂) / (1 - ρ₁ * ρ₂) + 1, fun x hx => ?_, fun ξ hξ => ?_⟩
  · obtain ⟨n, lam, h1, h2, hx'⟩ :=
      compact_support_of_mul_lt_one_aux hρ₁0 hρ₂0 (abs_nonneg x) (hbig _ hx)
    rw [← hfabs, hx']
    exact (hK.vanish hf hρ₁0 hρ₁ hρ₂ h1 h2).1 n
  · obtain ⟨k, μ, h1, h2, hξ'⟩ :=
      compact_support_of_mul_lt_one_aux hρ₂0 hρ₁0 (abs_nonneg ξ) (by linarith [hbig _ hξ])
    have hμ : 0 < μ := hρ₂0.trans h1
    have hF := (hK.vanish hf hρ₁0 hρ₁ hρ₂ (lam := μ⁻¹)
      (by rw [← one_div, lt_div_iff₀ hμ]; linarith)
      (by rw [inv_mul_lt_iff₀ hμ, mul_one]; exact h1)).2 k
    rw [div_inv_eq_mul, ← hξ', hFeven] at hF
    rw [fourierC_eq_cosTransform hf.even hf.integrable, ← fourierRe_eq_cosTransform hf, hF,
      Complex.ofReal_zero]

end Research.SignUncertainty
