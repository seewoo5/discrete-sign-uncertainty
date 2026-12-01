import ForMathlib.Analysis.Fourier.FourierTransform
import ForMathlib.MeasureTheory.Function.L1Space.Integrable
import SignUncertainty.UpperBound.Prepared
/-!
# The upper bound `limsup A_s^disc(q)/√(2q+1) ≤ A_s(1)`, for both signs

Proposition 3.1 of the manuscript, for either sign. The periodization `P_N f` (the
discretization (3.2)) of a prepared function `f` (Proposition 2.2) is an `s`-eigenvector of the
DFT by Proposition 3.2, with a strict origin sign for large `N` and positive entries beyond
`R√N` (`eventually_feasible_of_prepared`).

For `s = +1`, prepared functions come from the strict-origin Schwartz approximation of
Gonçalves, Oliveira e Silva and Ramos, *On regularity and mass concentration phenomena for
the sign uncertainty principle*, J. Geom. Anal. 31 (2021), arXiv:2003.10765v2, §2.2
(Propositions 2–3, Lemma 4 and (2.14)). It is not proved here: in this file it is the hypothesis
`StrictOriginApproximation`, proved in `Regularity.lean`. For `s = -1` they are constructed in
`MinusPrepared.lean` and `MinusValue.lean`.
-/

open MeasureTheory Real Finset Filter Topology
open Informal
open scoped FourierTransform SchwartzMap

namespace Research.SignUncertainty

set_option doc.verso true in
/-- *Strict-origin Schwartz approximation* (regularity paper, §2.2, (2.14)): for every
$`R > A_+(1)` there is a real even Schwartz function $`h \in \mathcal{A}_+(1)` with $`\hat h = h`,
$`h(0) < 0` and $`r(h) < R`. This is the equality
$`A_+(1) = \inf\{r(h) : h \in \tilde{\mathcal{A}}_+^{\mathcal{S}}(1)\}` of the source, in the form
used in the proof of Proposition 2.2 of the manuscript. -/
def StrictOriginApproximation : Prop :=
  ∀ R : ℝ, signConst 1 < R → ∃ h : 𝓢(ℝ, ℝ), Admissible 1 h ∧
    𝓕 (fun x => (h x : ℂ)) = (fun x => (h x : ℂ)) ∧ h 0 < 0 ∧ signRadius h < R

/-- Linearity of the Fourier transform of real integrable functions. -/
lemma fourierC_add_mul {g₁ g₂ : ℝ → ℝ} (h₁ : Integrable g₁) (h₂ : Integrable g₂) (c ξ : ℝ) :
    𝓕 (fun x => ((g₁ x + c * g₂ x : ℝ) : ℂ)) ξ =
      𝓕 (fun x => (g₁ x : ℂ)) ξ + c * 𝓕 (fun x => (g₂ x : ℂ)) ξ := by
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  rw [Real.fourier_fun_add h₁.complex_ofReal (h₂.complex_ofReal.const_mul _), Real.fourier_const_mul]

/-- The Gaussian `e^{-πx²}` is self-Fourier. -/
lemma fourierC_gaussian (ξ : ℝ) :
    𝓕 (fun x => ((Real.exp (-π * x ^ 2) : ℝ) : ℂ)) ξ = Real.exp (-π * ξ ^ 2) := by
  simpa using congrFun (fourier_gaussian_pi (b := 1) (by simp)) ξ

lemma exp_neg_pi_sq_le (x : ℝ) : Real.exp (-π * x ^ 2) ≤ 1 / (1 + x ^ 2) := by
  rw [neg_mul, Real.exp_neg, inv_eq_one_div]
  gcongr
  nlinarith [Real.add_one_le_exp (π * x ^ 2), Real.pi_gt_three]

lemma schwartz_real_decay (h : 𝓢(ℝ, ℝ)) : ∃ C, Decay h C := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 h + SchwartzMap.seminorm ℝ 2 0 h, fun x => ?_⟩
  have h0 := SchwartzMap.norm_le_seminorm ℝ h x
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ h 2 x
  simp only [Real.norm_eq_abs, sq_abs] at h0 h2
  exact (le_div_iff₀ (by positivity)).2 (by linarith)

set_option doc.verso true in
/-- The case $`s = +1` of Proposition 2.2. Gonçalves–Oliveira e Silva–Ramos 2021 (§2.2, Lemma 4
and (2.14)) give a Schwartz function $`h_0` with $`\hat h_0 = h_0`, $`h_0(0) < 0` and
$`r(h_0) < R`. Then $`h_0 + \varepsilon e^{-\pi x^2}` with $`\varepsilon = -h_0(0)/2` works. -/
@[blueprint "prop:strict-sup.plus" (autoDeps := true)]
theorem preparedApprox_plus (hreg : StrictOriginApproximation) : PreparedApprox 1 := by
  intro R hR
  obtain ⟨h, hadm, hF, h0, hr⟩ := hreg R hR
  obtain ⟨r, hr'⟩ := hadm.eventuallyNonneg
  obtain ⟨r₀, ⟨-, hr₀⟩, hr₀R⟩ := exists_lt_of_csInf_lt
    (by exact ⟨max r 1, by positivity, fun x hx => hr' x ((le_max_left _ _).trans hx)⟩) hr
  obtain ⟨C, hC⟩ := schwartz_real_decay h
  set a : ℝ := -h 0 with ha
  have ha_pos : 0 < a := by linarith
  have hG0 (x : ℝ) : 0 < a / 2 * Real.exp (-π * x ^ 2) := by positivity
  refine ⟨fun x => h x + a / 2 * Real.exp (-π * x ^ 2), fun x => by simp [hadm.even], by fun_prop,
    ⟨C + a / 2, fun x => ?_⟩, fun ξ => ?_, by simp; linarith,
    fun x hx => add_pos_of_nonneg_of_pos (hr₀ x (hr₀R.le.trans hx)) (hG0 x)⟩
  · calc _ ≤ |h x| + a / 2 * Real.exp (-π * x ^ 2) :=
          (abs_add_le _ _).trans_eq (by rw [abs_of_pos (hG0 x)])
      _ ≤ C / (1 + x ^ 2) + a / 2 * (1 / (1 + x ^ 2)) := by
        gcongr
        exacts [hC x, exp_neg_pi_sq_le x]
      _ = (C + a / 2) / (1 + x ^ 2) := by ring
  · rw [fourierC_add_mul h.integrable (integrable_exp_neg_mul_sq Real.pi_pos), fourierC_gaussian,
      congrFun hF ξ]
    simp

set_option doc.verso true in
/-- The main step of the proof of Proposition 3.1. If $`h` has the properties of Proposition 2.2 for
$`s` at the radius $`R > 0`, then for every large $`q`, with $`N = 2q + 1`, some
$`f \in \mathscr A_s^{\mathrm{disc}}(q)` has $`k_s(f) \le \lceil R\sqrt N\rceil`. The witness is
$`D_N h/(D_N h)(q)`. -/
@[blueprint "prop:lim-upperbound.discretized" (autoDeps := true)]
theorem eventually_feasible_of_prepared {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R)
    {f : ℝ → ℝ} (hf : Prepared s R f) :
    ∀ᶠ q : ℕ in atTop, FeasibleVec s q ⌈R * √(2 * q + 1)⌉₊ := by
  have habs : |s| = 1 := (abs_eq zero_le_one).2 hs
  obtain ⟨C, hC⟩ := hf.decay
  have hP : PoissonPair f fun x => s * f x :=
    ⟨hf.even, hf.continuous, continuous_const.mul hf.continuous,
      fun ξ => (hf.eigen ξ).trans (Complex.ofReal_mul _ _).symm, ⟨C, hC⟩,
      ⟨C, fun x => by simpa [abs_mul, habs] using hC x⟩⟩
  have h1 : Tendsto (fun q : ℕ => 2 * (q : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  -- the aliases at the origin are eventually smaller than `-s f(0)`
  have hev1 : ∀ᶠ q : ℕ in atTop, 4 * C * zetaZ / (2 * q + 1) < -(s * f 0) :=
    (tendsto_const_nhds.div_atTop h1).eventually (gt_mem_nhds (neg_pos.2 hf.origin))
  have hev2 : ∀ᶠ q : ℕ in atTop, 2 * R + 3 ≤ √(2 * q + 1) :=
    (Real.tendsto_sqrt_atTop.comp h1).eventually_ge_atTop _
  filter_upwards [hev1, hev2] with q hq1 hq2
  have hceil : ⌈R * √(2 * q + 1)⌉₊ ≤ q := Nat.ceil_le.2 <| by
    linarith [Real.sq_sqrt (x := 2 * q + 1) (by positivity),
      mul_nonneg (Real.sqrt_nonneg (2 * q + 1 : ℝ)) (sub_nonneg.2 hq2)]
  have hcut (n : ℤ) (hn : (⌈R * √(2 * q + 1)⌉₊ : ℤ) ≤ |n|) : R ≤ |(n : ℝ)| * mesh q := by
    rw [mesh, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  refine (feasible_iff_exists_eigenFeasible hs).2 ⟨period q f, period_neg hf.even,
    fun n _ => (dft_period hP q n).trans tsum_mul_left, ?_,
    period_pos hC hf.tail (mem_residues.2 (by simp)) (hcut q (by simpa using hceil)),
    fun n hn hnq => (period_pos hC hf.tail (mem_residues.2 hnq) (hcut n hn)).le⟩
  have h0 := abs_period_sub_le hC (mem_residues.2 (by simp) : (0 : ℤ) ∈ residues q)
  simp only [Int.cast_zero, zero_mul] at h0
  rcases hs with rfl | rfl <;> linarith [abs_le.1 h0]

end Research.SignUncertainty
