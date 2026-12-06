import SignUncertainty.Discrete.DFT
/-!
# Negative sign: the tent witness `A₋^disc(q) ≤ ⌈√(2q+1)⌉`

Proposition 4.1 of the manuscript. Let `N = 2q+1` and `ℓ = ⌈√N⌉`. As in its proof, the witness
is built from the tent `f₀(n) = max(ℓ - |n|, 0)`, whose transform is
`f̂₀(n) = N^{-1/2} |∑_{j=0}^{ℓ-1} e^{2πijn/N}|² ≥ 0`: expanding the square gives
`∑_{0 ≤ a, b ≤ ℓ-1} e^{2πi(a-b)n/N}`, and `f₀(m)` is the number of pairs `(a, b)` with
`a - b = m`. The function `f = f̂₀ - f₀` is an even `-1`-eigenfunction with
`f(0) = ℓ²/√N - ℓ ≥ 0`, with `f = f̂₀ ≥ 0` on `ℓ ≤ |n| ≤ q`, where `f₀` vanishes, and with
`f(q) > 0` because `N ∤ ℓq`.
-/

open MeasureTheory Real Finset Filter Topology
open Informal
open scoped ComplexConjugate

namespace SignUncertainty

/-! ### The tent and its transform -/

/-- The tent `f₀(n) = max(ℓ - |n|, 0)`. -/
private noncomputable def tent (ℓ : ℕ) (n : ℤ) : ℝ :=
  max (ℓ - |(n : ℝ)|) 0

private lemma tent_neg (ℓ : ℕ) (n : ℤ) : tent ℓ (-n) = tent ℓ n := by simp [tent]

/-- `f₀(m)` is the number of pairs `(a, b)` with `0 ≤ a, b ≤ ℓ - 1` and `a - b = m`. -/
private lemma tent_eq_sum (ℓ : ℕ) (m : ℤ) :
    tent ℓ m = ∑ a ∈ range ℓ, ∑ b ∈ range ℓ, if (a : ℤ) - b = m then 1 else 0 := by
  have hnat (p : ℕ) :
      ∑ a ∈ range ℓ, ∑ b ∈ range ℓ, (if (a : ℤ) - b = p then 1 else 0 : ℝ) = ((ℓ - p : ℕ) : ℝ) := by
    have h (x y : ℕ) : (x : ℤ) - y = p ↔ x = y + p := by lia
    rw [sum_comm]
    simp [h, ← Nat.lt_sub_iff_add_lt, ← Nat.Iio_eq_range]
  have hneg (p : ℕ) : ∑ a ∈ range ℓ, ∑ b ∈ range ℓ, (if (a : ℤ) - b = -p then 1 else 0 : ℝ) =
      ∑ a ∈ range ℓ, ∑ b ∈ range ℓ, (if (a : ℤ) - b = p then 1 else 0 : ℝ) := by
    simpa only [← neg_eq_iff_eq_neg, neg_sub] using sum_comm
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg m <;> rw [tent] <;>
    [rw [hnat]; rw [hneg, hnat]] <;> rcases le_total p ℓ with h | h <;> simp [h]

/-- Expanding the square: `|∑_{j=0}^{ℓ-1} e^{ijx}|² = ∑_{0 ≤ a, b ≤ ℓ-1} cos((a - b)x)`. -/
private lemma norm_sum_exp_sq (ℓ : ℕ) (x : ℝ) :
    ‖∑ j ∈ range ℓ, Complex.exp (j * x * Complex.I)‖ ^ 2 =
      ∑ a ∈ range ℓ, ∑ b ∈ range ℓ, Real.cos (((a : ℤ) - b : ℤ) * x) := by
  set z := ∑ j ∈ range ℓ, Complex.exp (j * x * Complex.I)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq z), ← Complex.mul_conj,
    map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.exp_re]
  simp [sub_mul, ← sub_eq_add_neg]

/-- `f̂₀(n) = N^{-1/2} |∑_{j=0}^{ℓ-1} e^{2πijn/N}|²`: expand the square and group the terms by the
value of `m = a - b`. -/
private lemma dft_tent {q ℓ : ℕ} (hℓ : ℓ ≤ q + 1) (n : ℤ) :
    dft q (tent ℓ) n = mesh q *
      ‖∑ j ∈ range ℓ, Complex.exp (j * (2 * π * n / (2 * q + 1) : ℝ) * Complex.I)‖ ^ 2 := by
  rw [norm_sum_exp_sq, dft]
  congr 1
  simp only [tent_eq_sum, sum_mul, sum_comm (s := residues q), boole_mul]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [sum_ite_eq, ite_eq_left (by grind [residues])]
  ring_nf

/-- `|∑_{j=0}^{ℓ-1} e^{ijx}|² > 0` unless `e^{iℓx} = 1`, by the geometric sum. -/
private lemma norm_sum_exp_pos {ℓ : ℕ} {x : ℝ} (h : ∀ k : ℤ, ℓ * x ≠ 2 * π * k) :
    0 < ‖∑ j ∈ range ℓ, Complex.exp (j * x * Complex.I)‖ ^ 2 := by
  have hz : ∑ j ∈ range ℓ, Complex.exp (x * Complex.I) ^ j ≠ 0 := fun hz ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 <| by
      rw [Complex.exp_nat_mul, ← sub_eq_zero, ← geom_sum_mul, hz, zero_mul]
    exact h k (by simpa [mul_comm] using congr_arg Complex.im hk)
  have : ∑ j ∈ range ℓ, Complex.exp (j * x * Complex.I) ≠ 0 := by
    simpa [← Complex.exp_nat_mul, mul_assoc] using hz
  exact pow_pos (norm_pos_iff.2 this) 2

set_option doc.verso true in
/-- The proof of Proposition 4.1. With $`N = 2q + 1`, $`\ell = \lceil\sqrt N\rceil` and
$`f_0(n) = \max(\ell - |n|, 0)`, the function $`f = \hat f_0 - f_0` satisfies the conditions of
Proposition 2.3(2) for $`s = -1` and $`k = \ell`, if $`q \ge 3`. -/
@[blueprint "prop:neg-upper.tent" (autoDeps := true)]
theorem feasible_tent {q : ℕ} (hq : 3 ≤ q) : Feasible (-1) q ⌈√(2 * q + 1)⌉₊ := by
  have hℓ : √(2 * q + 1) ≤ ⌈√(2 * q + 1)⌉₊ := Nat.le_ceil _
  have hℓ0 : 0 < ⌈√(2 * q + 1)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hℓq : ⌈√(2 * q + 1)⌉₊ ≤ q :=
    Nat.ceil_le.2 <| Real.sqrt_le_iff.2 ⟨by positivity, by rify at hq; nlinarith⟩
  generalize ⌈√(2 * q + 1)⌉₊ = ℓ at *
  have hdft := dft_tent (q := q) (by lia : ℓ ≤ q + 1)
  have hzero (n : ℤ) (hn : ℓ ≤ |n|) : tent ℓ n = 0 :=
    max_eq_right (sub_nonpos.2 (by exact_mod_cast hn))
  refine (feasible_iff_exists_eigenFeasible (Or.inr rfl)).2
    ⟨fun n ↦ dft q (tent ℓ) n + -1 * tent ℓ n, fun n ↦ by simp [dft_neg, tent_neg],
      fun n hn ↦ by rw [dft_add, dft_smul, dft_dft (tent_neg ℓ) hn]; ring, ?_, ?_,
      fun n hn _ ↦ by
        rw [hzero n hn, hdft, mul_zero, add_zero]
        exact mul_nonneg (mesh_pos q).le (sq_nonneg _)⟩
  · -- `f(0) = ℓ²/√N - ℓ ≥ 0`, since `ℓ ≥ √N`.
    have h1 : 1 ≤ mesh q * ℓ :=
      (mesh_mul_sqrt q).symm.le.trans (mul_le_mul_of_nonneg_left hℓ (mesh_pos q).le)
    simp [hdft, tent]
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  · -- `f(q) = f̂₀(q) > 0`: otherwise `N ∣ ℓq`, impossible as `gcd(q, N) = 1` and `0 < ℓ < N`.
    simp only [hzero q (by simpa using hℓq), hdft, Int.cast_natCast, mul_zero, add_zero]
    refine mul_pos (mesh_pos q) (norm_sum_exp_pos fun k hk ↦ ?_)
    have : ℓ * q = (2 * q + 1) * k := by field_simp at hk; exact_mod_cast hk
    have := Int.le_of_dvd (by lia) <| IsCoprime.dvd_of_dvd_mul_right ⟨1, -2, by ring⟩ ⟨k, this⟩
    lia

set_option doc.verso true in
/-- *Proposition 4.1.* For $`q \ge 3`,
$`\mathrm A_-^{\mathrm{disc}}(q) \le \lceil\sqrt{2q+1}\rceil`. -/
@[blueprint "prop:neg-upper" (autoDeps := true)]
theorem discConst_neg_le_ceil {q : ℕ} (hq : 3 ≤ q) : discConst (-1) q ≤ ⌈√(2 * q + 1)⌉₊ :=
  discConst_le (feasible_tent hq)

end SignUncertainty
