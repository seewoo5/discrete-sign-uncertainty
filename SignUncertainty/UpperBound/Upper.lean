import ForMathlib.Analysis.Fourier.FourierTransform
import ForMathlib.MeasureTheory.Function.L1Space.Integrable
import SignUncertainty.UpperBound.Prepared
/-!
# The discretization step of Proposition 3.1 and the case `s = +1` of Proposition 2.4

This file proves two statements of the manuscript.

* `eventually_feasible_of_prepared`, for either sign, is the main step of the proof of
  Proposition 3.1 of the manuscript, `limsup_q A_s^disc(q)/√(2q+1) ≤ A_s(1)`, which is completed
  in `Main.lean` (`eventually_discConst_div_lt`). The discretization `D_N f` of (3.2) (`period`)
  of a prepared function `f` (the properties of Proposition 2.4) is an `s`-eigenvector of the DFT
  by Proposition 3.2, has a strict origin sign for large `N` and is positive beyond `R√N`.
* `preparedApprox_plus` is the case `s = +1` of Proposition 2.4 of the manuscript. As in the
  manuscript, it adds a small Gaussian to a function given by Gonçalves–Oliveira e Silva–Ramos
  2021.

The input from Gonçalves–Oliveira e Silva–Ramos 2021 is the hypothesis
`StrictOriginApproximation`, which follows from §2.2 of that paper (Propositions 2–3, Lemma 4
and (2.14)). It is a statement of that paper, not of the manuscript, and is proved as
`strictOriginApproximation` in `PositiveSign/Regularity.lean`. The case `s = -1` of
Proposition 2.4 of the manuscript is `preparedApprox_minus` (`NegativeSign/MinusValue.lean`).

Gonçalves–Oliveira e Silva–Ramos 2021: F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos, *On
regularity and mass concentration phenomena for the sign uncertainty principle*, J. Geom. Anal.
31 (2021), arXiv:2003.10765v2.
-/

open MeasureTheory Real Finset Filter Topology
open Informal
open scoped FourierTransform SchwartzMap

namespace SignUncertainty

set_option doc.verso true in
/-- A statement of Gonçalves–Oliveira e Silva–Ramos 2021, not of the manuscript: for every
$`R > \mathrm A_+(1)` there is a real even Schwartz function $`h \in \mathscr A_+(1)` with
$`\hat h = h`, $`h(0) < 0` and $`r(h) < R`. This is the equality
$`\mathrm A_+(1) = \inf\{r(h) : h \in \tilde{\mathscr A}_+^{\mathcal S}(1)\}` of §2.2 of
Gonçalves–Oliveira e Silva–Ramos 2021 (Propositions 2–3, Lemma 4 and (2.14) there), in the form
used in the proof of Proposition 2.4 of the manuscript. It is proved as
{lit}`strictOriginApproximation` in {lit}`PositiveSign/Regularity.lean`. -/
def StrictOriginApproximation : Prop :=
  ∀ R : ℝ, signConst 1 < R → ∃ h : 𝓢(ℝ, ℝ), Admissible 1 h ∧
    𝓕 (fun x ↦ (h x : ℂ)) = (fun x ↦ (h x : ℂ)) ∧ h 0 < 0 ∧ signRadius h < R

/-- A real Schwartz function is `O((1 + x²)⁻¹)`. -/
lemma schwartz_real_decay (h : 𝓢(ℝ, ℝ)) : ∃ C, Decay h C := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 h + SchwartzMap.seminorm ℝ 2 0 h, fun x ↦ ?_⟩
  have h0 := SchwartzMap.norm_le_seminorm ℝ h x
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ h 2 x
  simp only [Real.norm_eq_abs, sq_abs] at h0 h2
  exact (le_div_iff₀ (by positivity)).2 (by linarith)

set_option doc.verso true in
/-- The case $`s = +1` of Proposition 2.4 of the manuscript, given
{lit}`StrictOriginApproximation` from Gonçalves–Oliveira e Silva–Ramos 2021. That statement
gives a real even Schwartz function $`h_0` with $`\hat h_0 = h_0`, $`h_0(0) < 0` and
$`r(h_0) < R`. Then $`h_0 + \varepsilon e^{-\pi x^2}` with $`\varepsilon = -h_0(0)/2` has the
properties of Proposition 2.4. -/
@[blueprint "prop:strict-sup.plus" (autoDeps := true)]
theorem preparedApprox_plus (hreg : StrictOriginApproximation) : PreparedApprox 1 := by
  intro R hR
  obtain ⟨h, hadm, hF, h0, hr⟩ := hreg R hR
  obtain ⟨r, hr'⟩ := hadm.eventuallyNonneg
  obtain ⟨r₀, ⟨-, hr₀⟩, hr₀R⟩ := exists_lt_of_csInf_lt
    (by exact ⟨max r 1, by positivity, fun x hx ↦ hr' x ((le_max_left _ _).trans hx)⟩) hr
  obtain ⟨C, hC⟩ := schwartz_real_decay h
  set a := -h 0 with ha
  have ha_pos : 0 < a := by linarith
  have hG0 (x : ℝ) : 0 < a / 2 * Real.exp (-π * x ^ 2) := by positivity
  refine ⟨fun x ↦ h x + a / 2 * Real.exp (-π * x ^ 2), fun x ↦ by simp [hadm.even], by fun_prop,
    ⟨C + a / 2, fun x ↦ ?_⟩, fun ξ ↦ ?_, by simp; linarith,
    fun x hx ↦ add_pos_of_nonneg_of_pos (hr₀ x (hr₀R.le.trans hx)) (hG0 x)⟩
  · have hG : Real.exp (-π * x ^ 2) ≤ 1 / (1 + x ^ 2) := by
      rw [neg_mul, Real.exp_neg, inv_eq_one_div]
      gcongr
      nlinarith [Real.add_one_le_exp (π * x ^ 2), Real.pi_gt_three]
    calc _ ≤ |h x| + a / 2 * Real.exp (-π * x ^ 2) :=
          (abs_add_le _ _).trans_eq (by rw [abs_of_pos (hG0 x)])
      _ ≤ C / (1 + x ^ 2) + a / 2 * (1 / (1 + x ^ 2)) := by gcongr; exact hC x
      _ = (C + a / 2) / (1 + x ^ 2) := by ring
  · -- the Gaussian `e^{-πx²}` is its own Fourier transform
    have hG : 𝓕 (fun x ↦ (Real.exp (-π * x ^ 2) : ℂ)) ξ = Real.exp (-π * ξ ^ 2) := by
      simpa using congrFun (fourier_gaussian_pi (b := 1) (by simp)) ξ
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    rw [Real.fourier_fun_add h.integrable.complex_ofReal
      ((integrable_exp_neg_mul_sq pi_pos).complex_ofReal.const_mul _), Real.fourier_const_mul, hG,
      congrFun hF ξ]
    simp

set_option doc.verso true in
/-- The main step of the proof of Proposition 3.1 of the manuscript. If $`h` has the properties
of Proposition 2.4 of the manuscript for $`s` at the radius $`R > 0`, then for every large $`q`,
with $`N = 2q + 1`, some $`f \in \mathscr A_s^{\mathrm{disc}}(q)` has
$`k_s(f) \le \lceil R\sqrt N\rceil`. The witness is $`D_N h/(D_N h)(q)`. -/
@[blueprint "prop:lim-upperbound.discretized" (autoDeps := true)]
theorem eventually_feasible_of_prepared {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R)
    {f : ℝ → ℝ} (hf : Prepared s R f) :
    ∀ᶠ q : ℕ in atTop, FeasibleVec s q ⌈R * √(2 * q + 1)⌉₊ := by
  have habs : |s| = 1 := (abs_eq zero_le_one).2 hs
  obtain ⟨C, hC⟩ := hf.decay
  have hP : PoissonPair f (s • f) :=
    ⟨hf.even, hf.continuous, hf.continuous.const_smul s,
      fun ξ ↦ (hf.eigen ξ).trans (Complex.ofReal_mul _ _).symm, ⟨C, hC⟩,
      ⟨C, fun x ↦ by simpa [abs_mul, habs] using hC x⟩⟩
  have h1 : Tendsto (fun q : ℕ ↦ 2 * (q : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  -- the aliases at the origin are eventually smaller than `-s f(0)`
  have hev1 : ∀ᶠ q : ℕ in atTop, 4 * C * zetaZ / (2 * q + 1) < -(s * f 0) :=
    (tendsto_const_nhds.div_atTop h1).eventually (gt_mem_nhds (neg_pos.2 hf.origin))
  have hev2 : ∀ᶠ q : ℕ in atTop, 2 * R + 3 ≤ √(2 * q + 1) :=
    (Real.tendsto_sqrt_atTop.comp h1).eventually_ge_atTop _
  filter_upwards [hev1, hev2] with q hq1 hq2
  have hceil : ⌈R * √(2 * q + 1)⌉₊ ≤ q := Nat.ceil_le.2 <| by
    linarith [Real.sq_sqrt (x := 2 * q + 1) (by positivity),
      mul_nonneg (Real.sqrt_nonneg (2 * q + 1)) (sub_nonneg.2 hq2)]
  have hcut (n : ℤ) (hn : ⌈R * √(2 * q + 1)⌉₊ ≤ |n|) : R ≤ |(n : ℝ)| * mesh q := by
    rw [mesh, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  refine (feasible_iff_exists_eigenFeasible hs).2 ⟨period q f, period_neg hf.even,
    fun n _ ↦ (dft_period hP q n).trans tsum_mul_left, ?_,
    period_pos hC hf.tail (mem_residues.2 (by simp)) (hcut q (by simpa using hceil)),
    fun n hn hnq ↦ (period_pos hC hf.tail (mem_residues.2 hnq) (hcut n hn)).le⟩
  have h0 := abs_period_sub_le hC (mem_residues.2 (by simp) : (0 : ℤ) ∈ residues q)
  simp only [Int.cast_zero, zero_mul] at h0
  rcases hs with rfl | rfl <;> linarith [abs_le.1 h0]

end SignUncertainty
