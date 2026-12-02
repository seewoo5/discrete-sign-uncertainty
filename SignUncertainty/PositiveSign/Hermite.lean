import ForMathlib.MeasureTheory.Function.L1Space.Integrable
import ForMathlib.RingTheory.Polynomial.Hermite.Basic
import ForMathlib.RingTheory.Polynomial.Hermite.Fourier
import SignUncertainty.LowerBound.Compactness
import SignUncertainty.UpperBound.Upper
/-!
# An explicit upper bound `A₊(1) ≤ 0.595`

This file proves the upper bound `A₊(1) ≤ 0.595` of Theorem 2 of Gonçalves–Oliveira e
Silva–Steinerberger 2017, a result of that paper, not of the manuscript. Gonçalves–Oliveira e
Silva–Ramos 2021 use this bound in Step 1 of their §2.1. The formalization uses it, through that
step (`exists_neg_near_origin`), to prove the strict-origin approximation (2.14) of
Gonçalves–Oliveira e Silva–Ramos 2021 (`strictOriginApproximation` in `Regularity.lean`), which
the manuscript cites in the proof of Proposition 2.2 for `s = +1`.

The eigenfunction below was found for the formalization; it need not be the test function of
Gonçalves–Oliveira e Silva–Steinerberger 2017. It is a combination of the four Hermite functions
`h_{4k}(x) = H_{4k}(√(2π) x) e^{-πx²}`, `k ≤ 3`, which are `+1`-eigenfunctions of the Fourier
transform, and it is admissible and nonnegative on `|x| ≥ 0.595`.

## The function

`hermF x = P(2πx²) e^{-πx²}`, where `P = hermP` is the integer polynomial `P(u) = u Q(u)` with
`Q(u) = 32u⁵ - 1056u⁴ + 15005u³ - 99190u² + 293670u - 303405` (`hermQ`). In terms of the
physicists' Hermite polynomials, `128 P(u) = -5753400 H₀ + 205260 H₄(√u) + (3125/2) H₈(√u) +
H₁₂(√u)`, so `hermF` combines `h₀, h₄, h₈, h₁₂`; the coefficients are rounded from a
floating-point linear program at radius `0.595`. Numerically (the same linear program on a grid),
`h₀, h₄, h₈` reach only about `0.601`, and `h₀, …, h₁₂` about `0.5934`, while the argument of
Step 1 in §2.1 of Gonçalves–Oliveira e Silva–Ramos 2021 works for radii up to about `0.5959`. The
function used here has `P(0) = 0`, and `Q` has a single real root `u ≈ 2.2218` (last sign change
`|x| ≈ 0.5947`); only the facts proved below enter the formal argument.

## Proof outline

* **Self-duality** (`hermF_fourier`). With `ψₙ(x) = (√(2π) x)ⁿ e^{-πx²}` (`hermPsi`),
  `𝓕ψₙ(ξ) = (-i)ⁿ Heₙ(√(2π) ξ) e^{-πξ²}`, where `Heₙ` (`hermHe`) is the probabilists' Hermite
  polynomial `Polynomial.hermite n` (`hermHe_eq_aeval`). This is
  `Polynomial.fourier_pow_mul_gaussian_eq_hermite_mul_gaussian` from `ForMathlib`, proved by a
  one-step induction on `n` via derivatives of the transform: differentiating under the integral
  sign gives `(𝓕ψₙ)' = -i √(2π) 𝓕ψₙ₊₁`, and `Heₙ₊₁(x) = x Heₙ(x) - Heₙ'(x)` gives
  `(Heₙ(√(2π) ξ) e^{-πξ²})' = -√(2π) Heₙ₊₁(√(2π) ξ) e^{-πξ²}`. Writing `hermF = ∑ⱼ pⱼ ψ₂ⱼ`,
  the identity `𝓕 hermF = hermF` reduces to the polynomial identity
  `∑ⱼ pⱼ (-1)ʲ He₂ⱼ(η) = P(η²)` (`herm_identity`), checked by `ring` from explicit
  `He₀, …, He₁₂`.
* **Positivity.** `Q ≥ 0` on `[20/9, ∞)` (`hermQ_nonneg`): on `[20/9, 5]` and `[5, 7]` a positive
  multiple of `Q` is a combination of `(u - a)ᵏ (b - u)⁵⁻ᵏ` with positive coefficients (Bernstein
  form), and `Q(7 + t)` has positive coefficients. Since `π > 3.14`, `|x| ≥ 0.595` gives
  `2πx² ≥ 20/9` (`hermF_tail`).

## References

* Gonçalves–Oliveira e Silva–Steinerberger 2017: F. Gonçalves, D. Oliveira e Silva,
  S. Steinerberger, *Hermite polynomials, linear flows on the torus, and an uncertainty principle
  for roots*, J. Math. Anal. Appl. 451 (2017).
* Gonçalves–Oliveira e Silva–Ramos 2021: F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos,
  *On regularity and mass concentration phenomena for the sign uncertainty principle*,
  J. Geom. Anal. 31 (2021), arXiv:2003.10765v2.
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform

namespace SignUncertainty

/-! ### Hermite polynomials and the functions `(√(2π) x)ⁿ e^{-πx²}` -/

/-- The probabilists' Hermite polynomial `Heₙ`, by its three-term recursion. -/
noncomputable def hermHe : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => x * hermHe (n + 1) x - (n + 1) * hermHe n x

/-- `hermHe n` is the probabilists' Hermite polynomial `Polynomial.hermite n`. -/
lemma hermHe_eq_aeval (n : ℕ) (x : ℝ) :
    hermHe n x = Polynomial.aeval x (Polynomial.hermite n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hermHe]
  | one => simp [hermHe]
  | more n ih₁ ih₂ =>
    rw [hermHe, ih₁, ih₂, Polynomial.hermite_add_two]
    simp

/-- `ψₙ(x) = (√(2π) x)ⁿ e^{-πx²}`. -/
noncomputable def hermPsi (n : ℕ) (x : ℝ) : ℝ :=
  (√(2 * π) * x) ^ n * Real.exp (-π * x ^ 2)

lemma hermPsi_integrable (n : ℕ) : Integrable (hermPsi n) :=
  ((integrable_rpow_mul_exp_neg_mul_sq pi_pos (neg_one_lt_zero.trans_le n.cast_nonneg)).const_mul
    (√(2 * π) ^ n)).congr (.of_forall fun x ↦ by simp [hermPsi, mul_pow, mul_assoc])

/-! ### The polynomial and its positivity certificate -/

/-- The coefficients `p₀, …, p₆` of `hermP`, with `p₀ = 0`. They satisfy
`128 P(u) = -5753400 H₀ + 205260 H₄(√u) + (3125/2) H₈(√u) + H₁₂(√u)` (physicists' Hermite
polynomials), with the Hermite coefficients rounded from a floating-point linear program.
Only the coefficients `pⱼ` enter the proofs below. -/
def hermCoef : ℕ → ℤ
  | 1 => -303405
  | 2 => 293670
  | 3 => -99190
  | 4 => 15005
  | 5 => -1056
  | 6 => 32
  | _ => 0

/-- `P(u) = ∑ⱼ pⱼ uʲ`; the eigenfunction is `P(2πx²) e^{-πx²}` (`hermF` below). -/
noncomputable def hermP (u : ℝ) : ℝ := ∑ j ∈ Finset.range 7, hermCoef j * u ^ j

lemma hermP_eq (u : ℝ) : hermP u =
    -303405 * u + 293670 * u ^ 2 - 99190 * u ^ 3 + 15005 * u ^ 4 - 1056 * u ^ 5 + 32 * u ^ 6 := by
  simp only [hermP, Finset.sum_range_succ, Finset.sum_range_zero, hermCoef]
  push_cast
  ring

/-- `Q(u) = P(u)/u`; its positivity on `[20/9, ∞)` gives the tail sign of `hermF`. -/
noncomputable def hermQ (u : ℝ) : ℝ :=
  32 * u ^ 5 - 1056 * u ^ 4 + 15005 * u ^ 3 - 99190 * u ^ 2 + 293670 * u - 303405

lemma hermP_eq_mul (u : ℝ) : hermP u = u * hermQ u := by
  rw [hermP_eq, hermQ]
  ring

lemma hermHe_add_four (n : ℕ) (x : ℝ) : hermHe (n + 4) x =
    (x ^ 2 - (2 * n + 5)) * hermHe (n + 2) x - (n + 2) * (n + 1) * hermHe n x := by
  simp only [hermHe, Nat.cast_add]
  ring

/-! Explicit even Hermite polynomials `He₀, He₂, …, He₁₂`. -/

lemma hermHe_0 (x : ℝ) : hermHe 0 x = 1 := rfl

lemma hermHe_2 (x : ℝ) : hermHe 2 x = x ^ 2 - 1 := by simp [hermHe, sq]

lemma hermHe_4 (x : ℝ) : hermHe 4 x = x ^ 4 - 6 * x ^ 2 + 3 := by
  rw [hermHe_add_four 0, hermHe_2, hermHe_0]
  ring

lemma hermHe_6 (x : ℝ) : hermHe 6 x = x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15 := by
  rw [hermHe_add_four 2, hermHe_4, hermHe_2]
  ring

lemma hermHe_8 (x : ℝ) : hermHe 8 x = x ^ 8 - 28 * x ^ 6 + 210 * x ^ 4 - 420 * x ^ 2 + 105 := by
  rw [hermHe_add_four 4, hermHe_6, hermHe_4]
  ring

lemma hermHe_10 (x : ℝ) : hermHe 10 x =
    x ^ 10 - 45 * x ^ 8 + 630 * x ^ 6 - 3150 * x ^ 4 + 4725 * x ^ 2 - 945 := by
  rw [hermHe_add_four 6, hermHe_8, hermHe_6]
  ring

lemma hermHe_12 (x : ℝ) : hermHe 12 x =
    x ^ 12 - 66 * x ^ 10 + 1485 * x ^ 8 - 13860 * x ^ 6 + 51975 * x ^ 4 - 62370 * x ^ 2
      + 10395 := by
  rw [hermHe_add_four 8, hermHe_10, hermHe_8]
  ring

/-! Positivity of `Q` on `[20/9, ∞)`: Bernstein-type certificates on `[20/9, 5]` and `[5, 7]`
(all coefficients positive) and a Taylor shift with positive coefficients on `[7, ∞)`. -/

private lemma hermQ_nonneg_piece1 (u : ℝ) (h1 : 20 / 9 ≤ u) (h2 : u ≤ 5) : 0 ≤ hermQ u := by
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s = 9 * u - 20 ∧ 0 ≤ s := ⟨_, rfl, by linarith⟩
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, r = 45 - 9 * u ∧ 0 ≤ r := ⟨_, rfl, by linarith⟩
  have key : 576650390625 * hermQ u = 811555 * r ^ 5 + 5362719525 * s * r ^ 4
      + 9171006300 * s ^ 2 * r ^ 3 + 4455520425 * s ^ 3 * r ^ 2 + 382342275 * s ^ 4 * r
      + 48420180 * s ^ 5 := by
    rw [hs, hr, hermQ]
    ring
  linarith [show (0 : ℝ) ≤ 576650390625 * hermQ u by rw [key]; positivity]

private lemma hermQ_nonneg_piece2 (u : ℝ) (h1 : 5 ≤ u) (h2 : u ≤ 7) : 0 ≤ hermQ u := by
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s = u - 5 ∧ 0 ≤ s := ⟨_, rfl, by linarith⟩
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, r = 7 - u ∧ 0 ≤ r := ⟨_, rfl, by linarith⟩
  have key : 32 * hermQ u = 820 * r ^ 5 + 2390 * s * r ^ 4 + 31300 * s ^ 2 * r ^ 3
      + 102840 * s ^ 3 * r ^ 2 + 113144 * s ^ 4 * r + 41058 * s ^ 5 := by
    rw [hs, hr, hermQ]
    ring
  linarith [show (0 : ℝ) ≤ 32 * hermQ u by rw [key]; positivity]

private lemma hermQ_pos_tail (u : ℝ) (h : 7 ≤ u) : 0 < hermQ u := by
  obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ, t = u - 7 ∧ 0 ≤ t := ⟨_, rfl, by linarith⟩
  have key : hermQ u =
      41058 + 46073 * t + 15211 * t ^ 2 + 1117 * t ^ 3 + 64 * t ^ 4 + 32 * t ^ 5 := by
    rw [ht, hermQ]
    ring
  exact key ▸ by positivity

/-- `Q(u) ≥ 0` for `u ≥ 20/9`. -/
lemma hermQ_nonneg (u : ℝ) (h : 20 / 9 ≤ u) : 0 ≤ hermQ u :=
  (le_or_gt u 5).elim (hermQ_nonneg_piece1 u h) fun h1 ↦
    (le_or_gt u 7).elim (hermQ_nonneg_piece2 u h1.le) fun h2 ↦ (hermQ_pos_tail u h2.le).le

/-! ### Self-duality -/

/-- The polynomial identity behind `𝓕f = f`: `∑ⱼ pⱼ (-1)ʲ He₂ⱼ(η) = P(η²)`. -/
lemma herm_identity (η : ℝ) :
    ∑ j ∈ Finset.range 7, hermCoef j * (-1) ^ j * hermHe (2 * j) η = hermP (η ^ 2) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hermCoef, Nat.reduceMul]
  rw [hermHe_0, hermHe_2, hermHe_4, hermHe_6, hermHe_8, hermHe_10, hermHe_12, hermP_eq]
  push_cast
  ring

/-- The eigenfunction `f(x) = P(2πx²) e^{-πx²}`. -/
noncomputable def hermF (x : ℝ) : ℝ := hermP (2 * π * x ^ 2) * Real.exp (-π * x ^ 2)

lemma hermF_eq_sum (x : ℝ) :
    hermF x = ∑ j ∈ Finset.range 7, hermCoef j * hermPsi (2 * j) x := by
  simp only [hermF, hermP, hermPsi, Finset.sum_mul, pow_mul, mul_pow (√(2 * π)) x,
    Real.sq_sqrt two_pi_pos.le]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma hermF_integrable : Integrable hermF :=
  funext hermF_eq_sum ▸ integrable_finsetSum _ fun j _ ↦ (hermPsi_integrable (2 * j)).const_mul _

lemma hermF_fourier (ξ : ℝ) : 𝓕 (fun x ↦ (hermF x : ℂ)) ξ = hermF ξ := by
  have hψ (n : ℕ) : 𝓕 (fun y ↦ (hermPsi n y : ℂ)) ξ =
      (-Complex.I) ^ n * hermHe n (√(2 * π) * ξ) * Real.exp (-π * ξ ^ 2) := by
    rw [hermHe_eq_aeval]
    exact Polynomial.fourier_pow_mul_gaussian_eq_hermite_mul_gaussian n ξ
  have key := herm_identity (√(2 * π) * ξ)
  rw [mul_pow, Real.sq_sqrt two_pi_pos.le] at key
  rw [funext fun x ↦ congrArg Complex.ofReal (hermF_eq_sum x)]
  push_cast
  rw [hermF, ← key,
    Real.fourier_fun_sum _ fun j _ ↦ (hermPsi_integrable (2 * j)).complex_ofReal.const_mul _]
  simp [Real.fourier_const_mul, hψ, pow_mul, Finset.sum_mul, mul_assoc]

/-! ### Admissibility and the bound -/

/-- `hermF ≥ 0` on `|x| ≥ 0.595`. -/
lemma hermF_tail (x : ℝ) (hx : 119 / 200 ≤ |x|) : 0 ≤ hermF x := by
  have hx2 : (119 / 200) ^ 2 ≤ x ^ 2 := sq_abs x ▸ pow_le_pow_left₀ (by norm_num) hx 2
  rw [hermF, hermP_eq_mul]
  exact mul_nonneg (mul_nonneg (by positivity) (hermQ_nonneg _ (by nlinarith [pi_gt_d2])))
    (exp_nonneg _)

lemma hermF_zero : hermF 0 = 0 := by
  simp [hermF, hermP_eq]

lemma hermF_admissible : Admissible 1 hermF where
  ne_zero := Function.ne_iff.2 ⟨2, by
    rw [hermF, hermP_eq_mul]
    exact (mul_pos (mul_pos (by positivity) (hermQ_pos_tail _ (by linarith [pi_gt_three])))
      (exp_pos _)).ne'⟩
  continuous := by
    unfold hermF hermP
    fun_prop
  even x := by simp [hermF]
  integrable := hermF_integrable
  integrable_fourier :=
    hermF_integrable.congr (.of_forall fun ξ ↦ by simp [fourierRe, hermF_fourier])
  eventuallyNonneg := ⟨119 / 200, hermF_tail⟩
  eventuallyNonneg_fourier := ⟨119 / 200, by simpa [fourierRe, hermF_fourier] using hermF_tail⟩
  fourier_zero_nonpos := by simp [fourierRe, hermF_fourier, hermF_zero]
  origin := by simp [hermF_zero]

/-- `𝒜₊(1)` is nonempty. -/
theorem exists_admissible_one : ∃ f : ℝ → ℝ, Admissible 1 f := ⟨hermF, hermF_admissible⟩

set_option doc.verso true in
/-- *The upper bound of Theorem 2 of Gonçalves–Oliveira e Silva–Steinerberger 2017*, used in Step 1
of §2.1 of Gonçalves–Oliveira e Silva–Ramos 2021; not a result of the manuscript:
$`\mathrm A_+(1) \le 0.595`. The proof uses an explicit Hermite–Gaussian eigenfunction. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.hermite-bound" (autoDeps := true)]
theorem signConst_one_le : signConst 1 ≤ 119 / 200 :=
  signConst_le_of_eigenfunction (Or.inl rfl) hermF_admissible (fun ξ ↦ by simp [hermF_fourier])
    hermF_tail

end SignUncertainty
