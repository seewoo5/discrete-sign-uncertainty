import OptimalFunctions.SignUncertainty.Discrete.DFT
/-!
# Negative sign: the tent witness `A₋^disc(q) ≤ ⌈√(2q+1)⌉`

Proposition 4.1 of the manuscript. Let `N = 2q+1` and `ℓ = ⌈√N⌉`. As in its proof, the witness
is built from the integer tent `T(n) = (ℓ - |n|)₊`, the autocorrelation of the indicator of
`{0, …, ℓ-1}`. So `T̂` is
`N^{-1/2}` times a Fejér sum, hence nonnegative. The vector `v = T̂ - T` is an even
`-1`-eigenvector with `v(0) = ℓ²/√N - ℓ ≥ 0`, with `v = T̂ ≥ 0` on `ℓ ≤ |n| ≤ q`, where `T`
vanishes, and with `v(q) > 0` because `N ∤ ℓq`.
-/

open MeasureTheory Real Finset Filter Topology
open Informal

namespace Research.SignUncertainty

/-! ### Fejér kernels as autocorrelations -/

/-- The autocorrelation `#{(a, b) ∈ {0, …, j-1}² : a - b = n}` of the indicator of
`{0, …, j-1}`; it equals `(j - |n|)₊` (an unnormalized Fejér kernel). -/
private noncomputable def autocorr (j : ℕ) (n : ℤ) : ℝ :=
  ∑ a ∈ range j, ∑ b ∈ range j, if (a : ℤ) - b = n then 1 else 0

/-- The Fejér sum `|∑_{a<j} e^{iax}|² = (∑_{a<j} cos(ax))² + (∑_{a<j} sin(ax))²`. -/
private noncomputable def fejer (j : ℕ) (x : ℝ) : ℝ :=
  (∑ a ∈ range j, Real.cos (x * a)) ^ 2 + (∑ a ∈ range j, Real.sin (x * a)) ^ 2

private lemma fejer_nonneg (j : ℕ) (x : ℝ) : 0 ≤ fejer j x := add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma fejer_zero (j : ℕ) : fejer j 0 = (j : ℝ) ^ 2 := by simp [fejer]

private lemma autocorr_neg (j : ℕ) (n : ℤ) : autocorr j (-n) = autocorr j n := by
  simpa only [autocorr, ← neg_eq_iff_eq_neg, neg_sub] using sum_comm

private lemma autocorr_zero (j : ℕ) : autocorr j 0 = j := by
  simp +contextual [autocorr, sub_eq_zero]

private lemma autocorr_natCast (j p : ℕ) : autocorr j p = ((j - p : ℕ) : ℝ) := by
  have h (x y : ℕ) : (x : ℤ) - y = p ↔ x = y + p := by lia
  rw [autocorr, sum_comm]
  simp [h, ← Nat.lt_sub_iff_add_lt, ← Nat.Iio_eq_range]

/-- `autocorr j n = (j - |n|)₊`. -/
private lemma autocorr_eq (j : ℕ) (n : ℤ) : autocorr j n = max 0 ((j : ℝ) - |(n : ℝ)|) := by
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> rcases le_total p j with h | h <;>
    simp [autocorr_neg, autocorr_natCast, h]

/-- Pairing an autocorrelation with `c` on the residues gives the double sum of `c(a - b)`. -/
private lemma sum_autocorr_mul {q j : ℕ} (hj : j ≤ q + 1) (c : ℤ → ℝ) :
    ∑ n ∈ residues q, autocorr j n * c n = ∑ a ∈ range j, ∑ b ∈ range j, c ((a : ℤ) - b) := by
  simp only [autocorr, sum_mul, sum_comm (s := residues q), sum_boole_mul]
  exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => ite_eq_left <| by grind [residues]

/-- The Fejér identity `∑_{a,b<j} cos(x(a - b)) = |∑_{a<j} e^{iax}|²`. -/
private lemma sum_cos_sub (j : ℕ) (x : ℝ) :
    ∑ a ∈ range j, ∑ b ∈ range j, Real.cos (x * (((a : ℤ) - b : ℤ) : ℝ)) = fejer j x := by
  simp [fejer, mul_sub, Real.cos_sub, sum_add_distrib, ← sum_mul_sum, sq]

/-- The DFT of an autocorrelation is a (nonnegative) Fejér sum. -/
private lemma dft_autocorr {q j : ℕ} (hj : j ≤ q + 1) (k : ℤ) :
    dft q (autocorr j) k = mesh q * fejer j (2 * π * k / (2 * q + 1)) := by
  simp [dft, sum_autocorr_mul hj, ← sum_cos_sub, mul_div_right_comm, mul_right_comm]

/-- `|∑_{a<j} e^{iax}|² > 0` unless `e^{ijx} = 1`, by the geometric sum. -/
private lemma fejer_pos {j : ℕ} {x : ℝ} (h : ∀ k : ℤ, (j : ℝ) * x ≠ 2 * π * k) :
    0 < fejer j x := by
  have hz : ∑ a ∈ range j, Complex.exp (x * Complex.I) ^ a ≠ 0 := fun hz => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 <| by
      rw [Complex.exp_nat_mul, ← sub_eq_zero, ← geom_sum_mul, hz, zero_mul]
    exact h k (by simpa [mul_comm] using congr_arg Complex.im hk)
  simpa [fejer, Complex.normSq_apply, ← Complex.exp_nat_mul, Complex.exp_re, Complex.exp_im, sq,
    mul_comm] using Complex.normSq_pos.2 hz

/-- The Fejér sum at the endpoint frequency `k = q` is positive for `0 < m < 2q+1`: otherwise
`2q+1 ∣ mq`, which is impossible since `q` is coprime to `2q+1`. -/
private lemma feasible_tent_aux {q m : ℕ} (hm : 0 < m) (hmq : m < 2 * q + 1) :
    0 < fejer m (2 * π * q / (2 * q + 1)) :=
  fejer_pos fun k hk => by
    have : (m : ℤ) * q = (2 * q + 1) * k := by field_simp at hk; exact_mod_cast hk
    have := Int.le_of_dvd (by lia) <| IsCoprime.dvd_of_dvd_mul_right ⟨1, -2, by ring⟩ ⟨k, this⟩
    lia

set_option doc.verso true in
/-- The proof of Proposition 4.1. With $`N = 2q + 1`, $`\ell = \lceil\sqrt N\rceil` and
$`f_0(n) = \max(\ell - |n|, 0)`, the function $`f = \hat f_0 - f_0` satisfies the conditions of
Proposition 2.3(2) for $`s = -1` and $`k = \ell`, if $`q \ge 3`. -/
@[blueprint "prop:neg-upper.tent" (autoDeps := true)]
theorem feasible_tent {q : ℕ} (hq : 3 ≤ q) : FeasibleVec (-1) q ⌈√(2 * q + 1)⌉₊ := by
  have hℓ : √(2 * q + 1) ≤ ⌈√(2 * q + 1)⌉₊ := Nat.le_ceil _
  have hℓ0 : 0 < ⌈√(2 * q + 1)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hℓq : ⌈√(2 * q + 1)⌉₊ ≤ q :=
    Nat.ceil_le.2 <| Real.sqrt_le_iff.2 ⟨by positivity, by rify at hq; nlinarith⟩
  generalize ⌈√(2 * q + 1)⌉₊ = ℓ at *
  have hdft := dft_autocorr (q := q) (by lia : ℓ ≤ q + 1)
  have hzero (n : ℤ) (hn : (ℓ : ℤ) ≤ |n|) : autocorr ℓ n = 0 := by
    rw [autocorr_eq, max_eq_left (sub_nonpos.2 (by exact_mod_cast hn))]
  refine (feasible_iff_exists_eigenFeasible (Or.inr rfl)).2
    ⟨fun n => dft q (autocorr ℓ) n + -1 * autocorr ℓ n, fun n => by simp [dft_neg, autocorr_neg],
      fun n hn => by rw [dft_add, dft_smul, dft_dft (autocorr_neg ℓ) hn]; ring, ?_, ?_,
      fun n hn _ => by
        simp only [hzero n hn, hdft, mul_zero, add_zero]
        exact mul_nonneg (mesh_pos q).le (fejer_nonneg _ _)⟩
  · have h1 : 1 ≤ mesh q * ℓ :=
      (mesh_mul_sqrt q).symm.le.trans (mul_le_mul_of_nonneg_left hℓ (mesh_pos q).le)
    simp only [hdft, autocorr_zero, Int.cast_zero, mul_zero, zero_div, fejer_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  · simp only [hzero q (by simpa using hℓq), hdft, Int.cast_natCast, mul_zero, add_zero]
    exact mul_pos (mesh_pos q) (feasible_tent_aux hℓ0 (by lia))

set_option doc.verso true in
/-- *Proposition 4.1.* For $`q \ge 3`,
$`\mathrm A_-^{\mathrm{disc}}(q) \le \lceil\sqrt{2q+1}\rceil`. -/
@[blueprint "prop:neg-upper" (autoDeps := true)]
theorem discConst_neg_le_ceil {q : ℕ} (hq : 3 ≤ q) : discConst (-1) q ≤ ⌈√(2 * q + 1)⌉₊ :=
  discConst_le (feasible_tent hq)

end Research.SignUncertainty
