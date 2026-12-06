import ForMathlib.Analysis.InnerProductSpace.WeakSeqCompact
import ForMathlib.Basic.ENNReal.Basic
import ForMathlib.MeasureTheory.Function.L2Space
import ForMathlib.MeasureTheory.Function.LpSeminorm.Indicator
import SignUncertainty.LowerBound.WeakFourier
/-!
# Compactness and the nonzero limit: `A_s(1) ≤ liminf A_s^disc(q)/√(2q+1)`

The proof of Proposition 3.4 of the manuscript.

Given normalized eigenfunctions `f_j` at levels `q_j → ∞` whose step functions `F_j = S_{N_j} f_j`
are nonnegative on `|x| ≥ R`, a subsequence converges weakly in `L²` to some `F₀`, by the weak
sequential compactness of bounded sets in a separable Hilbert space
(`InnerProductSpace.exists_tendsto_inner_subseq_of_norm_le`). Testing the
weak convergence against suitable functions shows that `F₀ ∈ L¹`, `F₀ ≥ 0` a.e. on `|x| > R`,
`∫ F₀ ≤ 0`, `F₀` is weakly even, and `F̂₀ = s F₀` weakly. The nonvanishing argument rules
out `F₀ = 0`. The continuous representative `F = s F̂₀` is then in `𝒜_s(1)` with `F̂ = s F`
and `F ≥ 0` on `|x| ≥ R`.
-/

open MeasureTheory Real Finset Filter Topology
open Informal
open scoped FourierTransform InnerProductSpace ContDiff

namespace SignUncertainty

/-- The `L²` pairing with a concrete square-integrable function is an integral. -/
lemma inner_toLp (F : Lp ℝ 2 (volume : Measure ℝ)) {g : ℝ → ℝ} (hg : MemLp g 2) :
    ⟪F, hg.toLp g⟫_ℝ = ∫ x, F x * g x := by
  simp only [L2.inner_toLp_right, Real.inner_apply]

/-- The `L²` pairing of two concrete square-integrable functions is an integral. -/
lemma inner_toLp_toLp {f g : ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x := by
  simp only [L2.inner_toLp_toLp, Real.inner_apply]

/-- A sequence of normalized `s`-eigenfunctions at levels `q_j → ∞` whose step functions are
nonnegative on `|x| ≥ R`. -/
structure LimitData (s R : ℝ) (qs : ℕ → ℕ) (fs : ℕ → ℤ → ℝ) : Prop where
  tendsto : Tendsto qs atTop atTop
  eigen : ∀ j, EigenNormalized s (qs j) (fs j)
  tail : ∀ j x, R ≤ |x| → 0 ≤ stair (qs j) (fs j) x

/-- `u_j → F` weakly in `L²`, tested against concrete square-integrable functions. -/
def WeakTo (u : ℕ → ℝ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, MemLp g 2 → Tendsto (fun j ↦ ∫ x, u j x * g x) atTop (𝓝 (∫ x, F x * g x))

section Limit

variable {s R : ℝ} {qs : ℕ → ℕ} {fs : ℕ → ℤ → ℝ} {F₀ : ℝ → ℝ}

/-- `∫ |F_j| = 1`. -/
lemma LimitData.integral_abs (hD : LimitData s R qs fs) (j : ℕ) :
    ∫ x, |stair (qs j) (fs j) x| = 1 :=
  (integral_abs_stair _).trans (hD.eigen j).norm

/-- `∫ F_j ≤ 0`. -/
lemma LimitData.integral_nonpos (hD : LimitData s R qs fs) (j : ℕ) :
    ∫ x, stair (qs j) (fs j) x ≤ 0 :=
  ((integral_stair _).trans ((hD.eigen j).eigen 0 (by simp [mem_residues]))).trans_le
    (hD.eigen j).origin

/-- A bounded function supported on a set of finite measure is square integrable. -/
lemma memLp_two_of_bound_of_finite {g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hSfin : volume S ≠ ⊤) (hg : AEStronglyMeasurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) : MemLp (S.indicator g) 2 :=
  memLp_indicator_of_bound hS.nullMeasurableSet hSfin hg.restrict C (.of_forall hC)

/-- A weak `L²` limit `F₀` of the step functions is integrable. (The proof shows `∫_S |F₀| ≤ 1`
for every set `S` of finite measure, using `∫ |F_j| = 1`.) -/
theorem LimitData.integrable_of_weakTo (hD : LimitData s R qs fs)
    (hF : MemLp F₀ 2) (hw : WeakTo (fun j ↦ stair (qs j) (fs j)) F₀) : Integrable F₀ := by
  refine integrable_of_forall_fin_meas_le 1 ENNReal.one_lt_top hF.aestronglyMeasurable
    fun S hS hSfin ↦ ?_
  set σ : ℝ → ℝ := fun x ↦ F₀ x / |F₀ x|
  have hσ : ∀ x, F₀ x * σ x = |F₀ x| := fun x ↦
    (mul_div_assoc' _ _ _).trans <| by rw [← abs_mul_abs_self, mul_self_div_self]
  have hsgb : ∀ x, |σ x| ≤ 1 := fun x ↦ by simp [σ, abs_div, div_self_le_one]
  have hg : MemLp (S.indicator σ) 2 := memLp_two_of_bound_of_finite hS hSfin
    (hF.aemeasurable.div hF.aemeasurable.abs).aestronglyMeasurable hsgb
  have hle := le_of_tendsto' (hw _ hg) fun j ↦
    (integral_mono ((memLp_stair _ _ 2).integrable_mul hg) (integrable_stair _ _).abs fun x ↦
      (le_abs_self _).trans <| (abs_mul _ _).trans_le <| mul_le_of_le_one_right (abs_nonneg _)
        ((norm_indicator_le_norm_self σ x).trans (hsgb x))).trans_eq (hD.integral_abs j)
  simp_rw [← Set.indicator_mul_right, hσ, integral_indicator hS] at hle
  have := isFiniteMeasure_restrict.2 hSfin
  rw [← ofReal_integral_norm_eq_lintegral_eNorm ((hF.restrict S).integrable one_le_two)]
  exact ENNReal.ofReal_le_one.2 hle

/-- `F₀ ≥ 0` almost everywhere on `|x| > R`. -/
theorem LimitData.ae_nonneg_of_weakTo (hD : LimitData s R qs fs) (hF : MemLp F₀ 2)
    (hw : WeakTo (fun j ↦ stair (qs j) (fs j)) F₀) : ∀ᵐ x, R < |x| → 0 ≤ F₀ x := by
  set S : Set ℝ := {x | R < |x|}
  have hg : MemLp (S.indicator (min F₀ 0)) 2 :=
    hF.of_le ((hF.aestronglyMeasurable.inf aestronglyMeasurable_const).indicator
      (measurableSet_lt measurable_const continuous_abs.measurable))
      (.of_forall fun x ↦ (norm_indicator_le_norm_self _ x).trans <| by
        rcases le_total (F₀ x) 0 with h | h <;> simp [h])
  have hnn : ∀ x, 0 ≤ F₀ x * S.indicator (min F₀ 0) x := fun x ↦ by
    rw [← Set.indicator_mul_right]
    exact Set.indicator_apply_nonneg fun _ ↦ by
      rcases le_total (F₀ x) 0 with h | h <;> simp [h, mul_self_nonneg]
  have hzero := (integral_eq_zero_iff_of_nonneg hnn (hF.integrable_mul hg)).1 <|
    le_antisymm (le_of_tendsto' (hw _ hg) fun j ↦ MeasureTheory.integral_nonpos fun x ↦ by
      rw [← Set.indicator_mul_right]
      exact Set.indicator_apply_nonpos fun hx ↦
        mul_nonpos_of_nonneg_of_nonpos (hD.tail j x hx.le) (min_le_right _ _))
    (integral_nonneg hnn)
  filter_upwards [hzero] with x hx hRx
  by_contra! hneg
  simp [S, hRx, min_eq_left hneg.le, hneg.ne] at hx

lemma memLp_indicator_Icc_one (B : ℝ) :
    MemLp ((Set.Icc (-B) B).indicator fun _ ↦ (1 : ℝ)) 2 :=
  memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1 (.inr measure_Icc_lt_top.ne)

/-- `∫ F₀ ≤ 0`. -/
theorem LimitData.integral_nonpos_of_weakTo (hD : LimitData s R qs fs)
    (hFi : Integrable F₀) (hw : WeakTo (fun j ↦ stair (qs j) (fs j)) F₀) :
    ∫ x, F₀ x ≤ 0 := by
  refine le_of_tendsto (intervalIntegral_tendsto_integral hFi tendsto_neg_atTop_atBot tendsto_id)
    ((eventually_ge_atTop (max R 0)).mono fun B hB ↦ ?_)
  have hg := memLp_indicator_Icc_one B
  have hle := le_of_tendsto' (hw _ hg) fun j ↦
    (integral_mono ((memLp_stair _ _ 2).integrable_mul hg) (integrable_stair _ _) fun x ↦ by
      by_cases hx : x ∈ Set.Icc (-B) B
      · simp [hx]
      · simpa [hx] using hD.tail j x (by grind [abs_le])).trans (hD.integral_nonpos j)
  simp_rw [← Set.indicator_mul_right, mul_one, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by grind : -B ≤ B)] at hle
  exact hle

/-- `F₀` is weakly even: it annihilates odd test functions. -/
theorem LimitData.integral_mul_odd_of_weakTo (hD : LimitData s R qs fs)
    (hw : WeakTo (fun j ↦ stair (qs j) (fs j)) F₀) {g : ℝ → ℝ} (hg : MemLp g 2)
    (hodd : ∀ x, g (-x) = -g x) : ∫ x, F₀ x * g x = 0 :=
  tendsto_nhds_unique (hw g hg) <| tendsto_const_nhds.congr fun j ↦ Eq.symm <| by
    simpa [stair_neg (hD.eigen j).even, hodd, integral_neg, CharZero.neg_eq_self_iff] using
      integral_neg_eq_self (fun x ↦ stair (qs j) (fs j) x * g x) volume

/-- A continuous function with `(1+x²)⁻¹` decay is square integrable. -/
lemma memLp_two_of_decay {ψ : ℝ → ℝ} (hc : Continuous ψ) {C : ℝ} (hd : Decay ψ C) :
    MemLp ψ 2 := by
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 <|
    (integrable_inv_one_add_sq.const_mul (C ^ 2)).mono' (hc.pow 2).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
  rw [norm_pow, Real.norm_eq_abs, ← div_eq_mul_inv]
  calc |ψ x| ^ 2 ≤ (C / (1 + x ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hd x) 2
    _ = C ^ 2 / (1 + x ^ 2) / (1 + x ^ 2) := by ring
    _ ≤ C ^ 2 / (1 + x ^ 2) := div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg x))

/-- `F̂₀ = s F₀` weakly, tested against even smooth compactly supported functions. -/
theorem LimitData.weak_fourier_of_weakTo (hs : s = 1 ∨ s = -1) (hD : LimitData s R qs fs)
    (hw : WeakTo (fun j ↦ stair (qs j) (fs j)) F₀) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (he : ∀ x, g (-x) = g x) :
    ∫ x, F₀ x * cosTransform g x = s * ∫ x, F₀ x * g x := by
  have hP := goodPair_of_smooth hg hc he
  obtain ⟨E, hE, hbound⟩ := weak_fourier_error hs hP
  obtain ⟨C, hC⟩ := hP.decay_right
  exact sub_eq_zero.1 <| tendsto_nhds_unique
    ((hw _ (memLp_two_of_decay hP.continuous_right hC)).sub
      ((hw _ (hg.continuous.memLp_of_hasCompactSupport hc)).const_mul s))
    (squeeze_zero_norm (fun j ↦ hbound (qs j) (fs j) (hD.eigen j)) (hE.comp hD.tendsto))

/-- Uniformly Lipschitz functions converging pointwise to `0` are eventually uniformly small
on a compact set (the finite-net argument). -/
lemma eventually_forall_abs_le_of_lipschitz {b : ℕ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ j ξ η, |b j ξ - b j η| ≤ L * |ξ - η|)
    (hpt : ∀ ξ, Tendsto (fun j ↦ b j ξ) atTop (𝓝 0)) {K : Set ℝ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ ξ ∈ K, |b j ξ| ≤ ε := by
  obtain ⟨t, -, htf, hcover⟩ := finite_cover_balls_of_compact hK
    (by positivity : 0 < ε / (2 * (L + 1)))
  have hev : ∀ᶠ j in atTop, ∀ η ∈ t, |b j η| < ε / 2 := (htf.eventually_all).2 fun η _ ↦
    (hpt η).abs.eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [hev] with j hl ξ hξ
  obtain ⟨η, hη, hξη⟩ := Set.mem_iUnion₂.1 (hcover hξ)
  rw [Metric.mem_ball, Real.dist_eq, ← div_div, lt_div_iff₀' (by positivity)] at hξη
  linarith [hl η hη, hlip j ξ η, abs_sub_abs_le_abs_sub (b j ξ) (b j η), abs_nonneg (ξ - η)]

lemma integral_mul_indicator {h g : ℝ → ℝ} {T : Set ℝ} (hT : MeasurableSet T) :
    ∫ x, h x * T.indicator g x = ∫ x in T, h x * g x := by
  simp_rw [← Set.indicator_mul_right, integral_indicator hT]

set_option doc.verso true in
/-- A step of the proof of Proposition 3.4: a weak limit $`F_0` of the step functions $`F_j` is not
zero. Suppose $`F_0 = 0` and let $`I = [-T, T]` with $`T > R`. The mass of $`F_j` outside $`I`
tends to zero. For $`x \in I`, the discrete Fourier identity
$`sF_j(x) = \int S_{N_j}f_j(y)\cos(2\pi[x]_j[y]_j)\,dy` and the rounding error give
$`|F_j(x)| \le |\int_I F_j(y)\cos(2\pi xy)\,dy| + \int_{I^c}|F_j| + 2\pi(T + 1)/\sqrt{N_j}`, which
tends to zero by weak convergence. Since $`|F_j| \le 1`, dominated convergence gives
$`\int_I |F_j| \to 0`, contradicting $`\|F_j\|_1 = 1`. -/
@[blueprint "prop:lim-lowerbound.nonzero" (autoDeps := true)]
theorem LimitData.not_ae_eq_zero_of_weakTo (hs : s = 1 ∨ s = -1) (hD : LimitData s R qs fs)
    (hw : WeakTo (fun j ↦ stair (qs j) (fs j)) F₀) : ¬ (F₀ =ᵐ[volume] 0) := by
  intro hF0
  set u : ℕ → ℝ → ℝ := fun j ↦ stair (qs j) (fs j)
  have hui : ∀ j, Integrable (u j) := fun j ↦ integrable_stair _ _
  have hw0 : ∀ g : ℝ → ℝ, MemLp g 2 → Tendsto (fun j ↦ ∫ x, u j x * g x) atTop (𝓝 0) :=
    fun g hg ↦ integral_eq_zero_of_ae (f := fun x ↦ F₀ x * g x)
      (hF0.mono fun x hx ↦ by simp [hx]) ▸ hw g hg
  set B : ℝ := |R| + 1
  set S : Set ℝ := Set.Icc (-B) B with hSdef
  have hSm : MeasurableSet S := measurableSet_Icc
  -- the exterior mass `e_j = ∫_{Sᶜ} |F_j| = ∫_{Sᶜ} F_j ≤ -∫_S F_j` tends to `0`
  set e : ℕ → ℝ := fun j ↦ ∫ x in Sᶜ, |u j x|
  have he : Tendsto e atTop (𝓝 0) := by
    refine squeeze_zero (g := fun j ↦ -∫ x in S, u j x)
      (fun j ↦ setIntegral_nonneg hSm.compl fun x _ ↦ abs_nonneg _) (fun j ↦ ?_)
      (by simpa [← hSdef, integral_mul_indicator hSm] using (hw0 _ (memLp_indicator_Icc_one B)).neg)
    have : e j = ∫ x in Sᶜ, u j x := setIntegral_congr_fun hSm.compl fun x hx ↦
      abs_of_nonneg (hD.tail j x ((le_abs_self R).trans <|
        (le_add_of_nonneg_right zero_le_one).trans (not_le.1 (abs_le.not.2 hx)).le))
    linarith [integral_add_compl hSm (hui j), hD.integral_nonpos j]
  have htotal (j : ℕ) : (∫ x in S, |u j x|) + e j = 1 :=
    (integral_add_compl hSm (hui j).abs).trans (hD.integral_abs j)
  -- `b_j(x) = ∫_S F_j(y) cos(2πxy) dy → 0` for every `x`, by weak convergence
  set b : ℕ → ℝ → ℝ := fun j x ↦ ∫ y in S, u j y * Real.cos (2 * π * x * y)
  have hb (x : ℝ) : Tendsto (fun j ↦ b j x) atTop (𝓝 0) := by
    simpa [integral_mul_indicator hSm] using hw0 _ (memLp_two_of_bound_of_finite hSm
      measure_Icc_lt_top.ne (by fun_prop) fun y ↦ Real.abs_cos_le_one (2 * π * x * y))
  -- hence `F_j(x) → 0` on `S`, and `∫_S |F_j| → 0` by dominated convergence with the bound `1`
  have hmesh : Tendsto (fun j ↦ mesh (qs j)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1
      ((tendsto_natCast_atTop_atTop.comp hD.tendsto).const_mul_atTop two_pos)))).congr fun j ↦ by
        simp [mesh, Function.comp_def]
  have hlim (x : ℝ) (hx : x ∈ S) : Tendsto (fun j ↦ |u j x|) atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ abs_nonneg _) (fun j ↦ (hD.eigen j).abs_stair_le hs hx) ?_
    simpa using ((hb x).abs.add he).add (hmesh.const_mul (2 * π * (B + 1)))
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hdom : Tendsto (fun j ↦ ∫ x in S, |u j x|) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := volume.restrict S)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ (hui j).abs.aestronglyMeasurable.restrict) (integrable_const 1)
      (fun j ↦ .of_forall fun x ↦ by
        simpa using (hD.eigen j).abs_stair_le_one hs x)
      (ae_restrict_of_forall_mem hSm hlim)
  have h1 := tendsto_nhds_unique (hdom.add he) (tendsto_const_nhds.congr fun j ↦ (htotal j).symm)
  norm_num at h1

/-- Fubini for the cosine transform: `∫ g · ĥ = ∫ h · ĝ`. -/
lemma integral_mul_cosTransform_comm {g h : ℝ → ℝ} (hg : Integrable g) (hh : Integrable h) :
    ∫ x, g x * cosTransform h x = ∫ y, h y * cosTransform g y := by
  simp_rw [cosTransform, ← integral_const_mul]
  rw [integral_integral_swap (((hg.mul_prod hh).mul_bdd (c := 1)
    (g := fun p : ℝ × ℝ ↦ Real.cos (2 * π * p.2 * p.1)) (by fun_prop)
    (.of_forall fun p ↦ Real.abs_cos_le_one _)).congr (.of_forall fun p ↦ mul_assoc _ _ _))]
  simp_rw [mul_left_comm (g _), mul_right_comm (2 * π)]

/-- For a smooth compactly supported `g = g_e + g_o` (even plus odd part), the weak identities
give `s ∫ F₀ ĝ = ∫ F₀ g`. -/
lemma LimitData.integral_mul_cosTransform_smooth (hs : s = 1 ∨ s = -1)
    (hD : LimitData s R qs fs) (hF : MemLp F₀ 2)
    (hw : WeakTo (fun j ↦ stair (qs j) (fs j)) F₀) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    s * ∫ y, F₀ y * cosTransform g y = ∫ y, F₀ y * g y := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hgn : ContDiff ℝ ∞ (fun x ↦ g (-x)) := hg.comp contDiff_neg
  have hgnc : HasCompactSupport (fun x ↦ g (-x)) := hgc.comp_homeomorph (Homeomorph.neg ℝ)
  set ge : ℝ → ℝ := fun x ↦ 1 / 2 * (g x + g (-x)) with hge
  set go : ℝ → ℝ := fun x ↦ 1 / 2 * (g x - g (-x)) with hgo
  have hge_smooth : ContDiff ℝ ∞ ge := contDiff_const.mul (hg.add hgn)
  have hge_supp : HasCompactSupport ge := (hgc.add hgnc).mul_left
  have hge2 : MemLp ge 2 := hge_smooth.continuous.memLp_of_hasCompactSupport hge_supp
  have hgo2 : MemLp go 2 :=
    (contDiff_const.mul (hg.sub hgn)).continuous.memLp_of_hasCompactSupport (hgc.sub hgnc).mul_left
  have hcos_eq : ∀ y, cosTransform g y = cosTransform ge y := fun y ↦ by
    have hi : ∀ f : ℝ → ℝ, Integrable f → Integrable fun x ↦ f x * Real.cos (2 * π * x * y) :=
      fun f hf ↦ hf.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x ↦ Real.abs_cos_le_one _)
    have h := integral_neg_eq_self (fun x ↦ g x * Real.cos (2 * π * x * y)) volume
    simp only [mul_neg, neg_mul, Real.cos_neg] at h
    simp only [cosTransform, hge, mul_assoc (1 / 2 : ℝ), integral_const_mul, add_mul, h,
      integral_add (hi g (hg.continuous.integrable_of_hasCompactSupport hgc))
        (hi _ (hgn.continuous.integrable_of_hasCompactSupport hgnc))]
    ring
  have e4 : ∫ y, F₀ y * g y = (∫ y, F₀ y * ge y) + ∫ y, F₀ y * go y :=
    (integral_congr_ae (.of_forall fun y ↦ by simp only [hge, hgo]; ring)).trans
      (integral_add (hF.integrable_mul hge2) (hF.integrable_mul hgo2))
  simp only [hcos_eq]
  rw [hD.weak_fourier_of_weakTo hs hw hge_smooth hge_supp fun x ↦ by
      simp only [hge, neg_neg]; ring, ← mul_assoc, hss, one_mul, e4,
    hD.integral_mul_odd_of_weakTo hw hgo2 fun x ↦ by simp only [hgo, neg_neg]; ring, add_zero]

set_option doc.verso true in
/-- A step of the proof of Proposition 3.4. Let $`f_j` be normalized $`s`-eigenfunctions at levels
$`q_j \to \infty` whose step functions $`F_j = S_{N_j}f_j` are nonnegative on $`|x| \ge R`. Then
some $`F \in \mathscr A_s(1)` satisfies $`\hat F = sF` and $`F \ge 0` on $`|x| \ge R`: the
continuous representative $`s\hat F_0` of a weak limit $`F_0` of a subsequence. -/
@[blueprint "prop:lim-lowerbound.limit" (autoDeps := true)]
theorem LimitData.exists_admissible (hs : s = 1 ∨ s = -1) (hD : LimitData s R qs fs) :
    ∃ F : ℝ → ℝ, Admissible s F ∧ (∀ ξ, 𝓕 (fun x ↦ (F x : ℂ)) ξ = s * F ξ) ∧
      ∀ x, R ≤ |x| → 0 ≤ F x := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  set U : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun j ↦
    (memLp_stair (qs j) (fs j) 2).toLp _ with hU
  have hUnorm : ∀ j, ‖U j‖ ≤ 1 := fun j ↦ (sq_le_one_iff₀ (norm_nonneg _)).1 <| by
    rw [← real_inner_self_eq_norm_sq, hU, inner_toLp_toLp, ← hD.integral_abs j]
    refine integral_mono ((memLp_stair _ _ 2).integrable_mul (memLp_stair _ _ 2))
      (integrable_stair _ _).abs fun x ↦ ?_
    rw [← abs_mul_abs_self]
    exact mul_le_of_le_one_left (abs_nonneg _) ((hD.eigen j).abs_stair_le_one hs x)
  obtain ⟨F₀, φ, hφ, hlim⟩ :=
    InnerProductSpace.exists_tendsto_inner_subseq_of_norm_le (𝕜 := ℝ) hUnorm
  set F0 : ℝ → ℝ := ⇑F₀
  have hF0 : MemLp F0 2 := Lp.memLp F₀
  have hD' : LimitData s R (qs ∘ φ) (fs ∘ φ) :=
    ⟨hD.tendsto.comp hφ.tendsto_atTop, fun j ↦ hD.eigen (φ j), fun j ↦ hD.tail (φ j)⟩
  have hw : WeakTo (fun j ↦ stair ((qs ∘ φ) j) ((fs ∘ φ) j)) F0 := fun g hg ↦ by
    have h := (hlim (hg.toLp g)).congr fun j ↦ inner_toLp_toLp _ _
    rw [inner_toLp] at h
    exact h
  have hFi : Integrable F0 := hD'.integrable_of_weakTo hF0 hw
  -- the continuous representative `F = s F̂₀`, equal to `F₀` almost everywhere
  set F : ℝ → ℝ := s • cosTransform F0 with hFdef
  have hFcont : Continuous F := .const_smul (continuous_of_dominated
    (bound := fun x ↦ |F0 x|) (fun ξ ↦ hFi.1.mul (by fun_prop))
    (fun ξ ↦ .of_forall fun x ↦ (norm_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
    hFi.abs (.of_forall fun x ↦ by fun_prop)) s
  have hae : F =ᵐ[volume] F0 := by
    filter_upwards [ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hFcont.locallyIntegrable.sub hFi.locallyIntegrable) fun g hg hgc ↦ by
        simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
        rw [integral_sub (f := fun x ↦ g x * F x) (g := fun x ↦ g x * F0 x)
          ((hg.continuous.mul hFcont).integrable_of_hasCompactSupport hgc.mul_right)
          (hFi.mul_of_top_right (hg.continuous.memLp_of_hasCompactSupport hgc)), sub_eq_zero]
        simp_rw [hFdef, Pi.smul_apply, smul_eq_mul, mul_left_comm (g _) s, integral_const_mul,
          integral_mul_cosTransform_comm (hg.continuous.integrable_of_hasCompactSupport hgc) hFi,
          hD'.integral_mul_cosTransform_smooth hs hF0 hw hg hgc, mul_comm]] with x hx
    simpa [sub_eq_zero] using hx
  have hFeven : ∀ x, F (-x) = F x := fun x ↦ by
    simp only [hFdef, Pi.smul_apply, cosTransform, mul_neg, Real.cos_neg]
  have hFint : Integrable F := hFi.congr hae.symm
  have hF0F : ∀ ξ, cosTransform F0 ξ = s * F ξ := fun ξ ↦ by
    simp only [hFdef, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hss, one_mul]
  have hFF : ∀ ξ, 𝓕 (fun x ↦ (F x : ℂ)) ξ = s * F ξ := fun ξ ↦ by
    rw [fourierC_eq_cosTransform hFeven hFint, ← Complex.ofReal_mul, ← hF0F]
    exact congrArg _ (integral_congr_ae (hae.mono fun x hx ↦ by simp only [hx]))
  have hFre : ∀ ξ, fourierRe F ξ = s * F ξ := fun ξ ↦ by simp [fourierRe, hFF]
  have hint : s * F 0 ≤ 0 := ((hF0F 0).symm.trans (by simp [cosTransform])).trans_le
    (hD'.integral_nonpos_of_weakTo hFi hw)
  -- the exterior sign, first on `|x| > R`, then on `|x| ≥ R` by continuity
  have hpos : ∀ x, R < |x| → 0 ≤ F x := by
    have hempty : {x : ℝ | R < |x|} ∩ {x | F x < 0} = ∅ := IsOpen.eq_empty_of_measure_zero
      ((isOpen_lt continuous_const continuous_abs).inter (isOpen_lt hFcont continuous_const))
      (μ := volume) <| measure_eq_zero_iff_ae_notMem.2 <| by
        filter_upwards [hae, hD'.ae_nonneg_of_weakTo hF0 hw] with x hx1 hx2 ⟨hxR, hxF⟩
        exact not_lt.2 (hx2 hxR) (hx1.symm.trans_lt hxF)
    exact fun x hx ↦ not_lt.1 fun hneg ↦ Set.eq_empty_iff_forall_notMem.1 hempty x ⟨hx, hneg⟩
  have htail : ∀ x, R ≤ |x| → 0 ≤ F x := fun x hx ↦ by
    rcases le_or_gt 0 x with h0 | h0
    · exact ge_of_tendsto (hFcont.continuousWithinAt (s := Set.Ioi x)).tendsto
        (eventually_nhdsWithin_of_forall fun y hy ↦ hpos y <|
          hx.trans_lt ((abs_of_nonneg h0).trans_lt (hy.trans_le (le_abs_self y))))
    · exact ge_of_tendsto (hFcont.continuousWithinAt (s := Set.Iio x)).tendsto
        (eventually_nhdsWithin_of_forall fun y hy ↦ hpos y <|
          hx.trans_lt ((abs_of_neg h0).trans_lt ((neg_lt_neg hy).trans_le (neg_le_abs y))))
  exact ⟨F, ⟨Function.ne_iff.2 <| not_forall.1 fun hall ↦ hD'.not_ae_eq_zero_of_weakTo hs hw
      (hae.symm.trans (.of_forall hall)), hFcont, hFeven, hFint, (hFint.const_mul s).congr
      (.of_forall fun ξ ↦ (hFre ξ).symm), ⟨R, htail⟩, ⟨R, fun ξ hξ ↦ (htail ξ hξ).trans_eq
      (by simp only [Pi.smul_apply, smul_eq_mul, hFre, ← mul_assoc, hss, one_mul])⟩,
    (hFre 0).trans_le hint, hint⟩, hFF, htail⟩

end Limit

set_option doc.verso true in
/-- A step of the proof of Proposition 3.4: if $`F \in \mathscr A_s(1)` satisfies $`\hat F = sF` and
$`F \ge 0` on $`|x| \ge R`, then $`\mathrm A_s(1) \le \sqrt{r(F)\,r(s\hat F)} = r(F) \le R`. -/
@[blueprint "prop:lim-lowerbound.eigenfunction-radius" (autoDeps := true)]
theorem signConst_le_of_eigenfunction {s R : ℝ} (hs : s = 1 ∨ s = -1) {F : ℝ → ℝ}
    (hF : Admissible s F) (hFF : ∀ ξ, 𝓕 (fun x ↦ (F x : ℂ)) ξ = s * F ξ)
    (htail : ∀ x, R ≤ |x| → 0 ≤ F x) : signConst s ≤ R := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hfun : s • fourierRe F = F := funext fun ξ ↦ by
    simp [fourierRe, hFF, ← mul_assoc, hss]
  have hRpos : 0 < R := by
    by_contra! hR
    have hnn : ∀ x, 0 ≤ F x := fun x ↦ htail x (hR.trans (abs_nonneg x))
    have h0 : ∫ x, F x = fourierRe F 0 := by
      simp [fourierRe, fourierC_eq_cosTransform hF.even hF.integrable, cosTransform]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hF.ne_zero
    exact hx (congr_fun ((Continuous.ae_eq_iff_eq volume hF.continuous continuous_const).1
      ((integral_eq_zero_iff_of_nonneg hnn hF.integrable).1
        (le_antisymm (h0.trans_le hF.fourier_zero_nonpos) (integral_nonneg hnn)))) x)
  calc signConst s ≤ √(signRadius F * signRadius (s • fourierRe F)) :=
        csInf_le ⟨0, Set.forall_mem_image.2 fun f _ ↦ Real.sqrt_nonneg _⟩ ⟨F, hF, rfl⟩
    _ = signRadius F := by
      rw [hfun]; exact Real.sqrt_mul_self (Real.sInf_nonneg fun r hr ↦ hr.1.le)
    _ ≤ R := csInf_le ⟨0, fun r hr ↦ hr.1.le⟩ ⟨hRpos, htail⟩

set_option doc.verso true in
/-- *Proposition 3.4*,
$`\mathrm A_s(1) \le \liminf_q \mathrm A_s^{\mathrm{disc}}(q)/\sqrt{2q+1}`, in the equivalent
form that its proof establishes: if for infinitely many $`q` some
$`f \in \mathscr A_s^{\mathrm{disc}}(q)` has $`k_s(f) \le R\sqrt{2q+1}`, then
$`\mathrm A_s(1) \le R`. -/
@[blueprint "prop:lim-lowerbound" (autoDeps := true)]
theorem signConst_le_of_frequently {s R : ℝ} (hs : s = 1 ∨ s = -1)
    (h : ∃ᶠ q : ℕ in atTop, ∃ k : ℕ, Feasible s q k ∧ k ≤ R * √(2 * q + 1)) :
    signConst s ≤ R := by
  obtain ⟨ψ, hψ, hP⟩ := Filter.extraction_of_frequently_atTop h
  choose k hk hkR using hP
  choose f hf using fun j ↦ (feasible_iff_exists_eigenFeasible hs).1 (hk j)
  set c : ℕ → ℝ := fun j ↦ mesh (ψ j) * ∑ m ∈ residues (ψ j), |f j m|
  have hcpos : ∀ j, 0 < c j := fun j ↦ mul_pos (mesh_pos _) <|
    (abs_pos.2 (hf j).endpoint.ne').trans_le
      (Finset.single_le_sum (fun m _ ↦ abs_nonneg (f j m)) (by simp [mem_residues]))
  set fs : ℕ → ℤ → ℝ := fun j n ↦ f j n / c j with hfs
  have hD : LimitData s R ψ fs := by
    refine ⟨hψ.tendsto_atTop, fun j ↦ ⟨fun n ↦ by simp only [hfs, (hf j).even], fun n hn ↦ ?_,
      (mul_div_assoc' _ _ _).trans_le (div_nonpos_of_nonpos_of_nonneg (hf j).origin (hcpos j).le),
      ?_⟩, fun j x hx ↦ stair_nonneg_of_tail (k := k j)
        (fun n hn hkn ↦ div_nonneg ((hf j).tail n hkn (mem_residues.1 hn)) (hcpos j).le)
        ((mul_le_mul_of_nonneg_right (hkR j) (mesh_pos _).le).trans_eq
          (by rw [mul_assoc, mul_comm (√ _) (mesh _), mesh_mul_sqrt, mul_one])) hx⟩
    · simp only [hfs, div_eq_inv_mul, dft_smul, (hf j).eigen n hn]
      ring
    · simp only [hfs, abs_div, abs_of_pos (hcpos j), ← Finset.sum_div, mul_div_assoc']
      exact div_self (hcpos j).ne'
  obtain ⟨F, hF, hFF, htail⟩ := hD.exists_admissible hs
  exact signConst_le_of_eigenfunction hs hF hFF htail

end SignUncertainty
