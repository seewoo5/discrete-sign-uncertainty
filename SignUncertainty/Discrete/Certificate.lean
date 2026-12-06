import SignUncertainty.Discrete.DFT
/-!
# Summation certificates for lower bounds on `A₋^disc(q)`

The pairing argument of the proofs of Theorems 1.2 and 1.3 of the manuscript (end of §4), which
also turns the certificate of Proposition A.1 into the square-order bound, isolated as two
reusable criteria.

* `not_feasible_of_certificate`: a weight `W` with `Ŵ = W`, `W ≥ 0`, `W(n) = 0` for
  `1 ≤ |n| < k` and `W(q) > 0` shows that `(k, q)` is not `-1`-feasible. For a `-1`-eigenfunction
  `f` that is nonnegative on `k ≤ |n| ≤ q`, symmetry of the DFT gives `∑ W f = -∑ W f`, while
  every term of `∑ W f` is nonnegative and the endpoint term is positive.
* `not_feasible_of_seed`: the certificate `W = b + b̂` built from an even seed `b` with
  `b, b̂ ≥ 0`, both vanishing on the gap, and `b(q) > 0`.
* `exists_summation_formula_of_certificate`, `exists_summation_formula_of_seed`: an even
  certificate gives the summation formula `f(0) + 2 ∑_{m=k}^{q} a(m) f(m) =
  f̂(0) + 2 ∑_{m=k}^{q} a(m) f̂(m)` for even `f`, with `a(m) = W(m)/W(0) ≥ 0` and `a(q) > 0`
  (the manuscript's form of the formula). The manuscript calls the certificate `a` and the
  coefficients `a/a(0)`; here they are `W` and `a`.
-/

open Real Finset
open Informal

namespace SignUncertainty

set_option doc.verso true in
/-- The pairing argument applied to the certificate of Proposition A.1: a $`W` with
$`\hat W = W`, $`W \ge 0`, $`W(n) = 0` for $`1 \le |n| < k` and $`W(q) > 0` shows that no
$`f \in \mathscr A_-^{\mathrm{disc}}(q)` has $`k_-(f) \le k`. -/
@[blueprint "prop:square-certificate.criterion" (autoDeps := true)]
theorem not_feasible_of_certificate {q k : ℕ} (W : ℤ → ℝ)
    (heigen : ∀ n ∈ residues q, dft q W n = W n) (hnonneg : ∀ n ∈ residues q, 0 ≤ W n)
    (hzero : ∀ n : ℤ, 1 ≤ |n| → |n| < k → W n = 0) (hpos : 0 < W q) :
    ¬ Feasible (-1) q k := by
  rw [feasible_iff_exists_eigenFeasible (Or.inr rfl)]
  rintro ⟨f, hf⟩
  have hsum := sum_mul_dft (q := q) W f
  simp +contextual only [hf.eigen, neg_mul, one_mul, mul_neg, sum_neg_distrib, heigen] at hsum
  have hterm (n : ℤ) (hn : n ∈ residues q) : 0 ≤ W n * f n := by
    obtain rfl | h0 := eq_or_ne n 0
    · exact mul_nonneg (hnonneg 0 hn) (by linarith [hf.origin])
    obtain h | h := le_or_gt (k : ℤ) |n|
    · exact mul_nonneg (hnonneg n hn) (hf.tail n h (mem_residues.1 hn))
    · simp [hzero n (Int.one_le_abs h0) h]
  linarith [sum_pos' hterm ⟨q, by simp [mem_residues], mul_pos hpos hf.endpoint⟩]

set_option doc.verso true in
/-- *The seed criterion.* For an even seed $`b` with $`b \ge 0` and $`\hat b \ge 0` on the
residues, both vanishing for $`1 \le |n| < k`, and $`b(q) > 0`, the weight $`b + \hat b` is a
certificate, as in the last step of the proof of Proposition 4.5, so $`(k, q)` is not
$`(-1)`-feasible. -/
theorem not_feasible_of_seed {q k : ℕ} (b : ℤ → ℝ) (heven : ∀ n, b (-n) = b n)
    (hb : ∀ n ∈ residues q, 0 ≤ b n) (hdb : ∀ n ∈ residues q, 0 ≤ dft q b n)
    (hzero : ∀ n : ℤ, 1 ≤ |n| → |n| < k → b n = 0)
    (hdzero : ∀ n : ℤ, 1 ≤ |n| → |n| < k → dft q b n = 0) (hpos : 0 < b q) :
    ¬ Feasible (-1) q k :=
  not_feasible_of_certificate (fun n ↦ b n + dft q b n)
    (fun n hn ↦ by rw [dft_add, dft_dft heven hn, add_comm])
    (fun n hn ↦ add_nonneg (hb n hn) (hdb n hn))
    (fun n h1 h2 ↦ by rw [hzero n h1 h2, hdzero n h1 h2, add_zero])
    (add_pos_of_pos_of_nonneg hpos (hdb q (by simp [mem_residues])))

set_option doc.verso true in
/-- The step of the proof of Theorem 1.3: an even $`W` with $`\hat W = W`, $`W \ge 0`, $`W(n) = 0`
for $`1 \le |n| < k` and $`W(q) > 0` gives the summation formula with sums over $`k \le m \le q`
and the coefficients $`a(m) = W(m)/W(0)`, by Proposition 2.1(1) and pairing $`m` with $`-m`. -/
@[blueprint "thm:summation-neg-one-general.certificate" (autoDeps := true)]
theorem exists_summation_formula_of_certificate {q k : ℕ} (hk : 1 ≤ k) (W : ℤ → ℝ)
    (heven : ∀ n, W (-n) = W n) (heigen : ∀ n ∈ residues q, dft q W n = W n)
    (hnonneg : ∀ n ∈ residues q, 0 ≤ W n) (hzero : ∀ n : ℤ, 1 ≤ |n| → |n| < k → W n = 0)
    (hpos : 0 < W q) :
    ∃ a : ℕ → ℝ, (∀ m ∈ Icc k q, 0 ≤ a m) ∧ 0 < a q ∧ ∀ f : ℤ → ℝ, (∀ n, f (-n) = f n) →
      f 0 + 2 * ∑ m ∈ Icc k q, a m * f m = dft q f 0 + 2 * ∑ m ∈ Icc k q, a m * dft q f m := by
  have h0 : 0 < W 0 := by
    rw [← heigen 0 (by simp [mem_residues]), dft]
    simpa using mul_pos (mesh_pos q) (hpos.trans_le (single_le_sum hnonneg (a := (q : ℤ))
      (by simp [mem_residues])))
  have hfold (g : ℤ → ℝ) (hg : ∀ n, g (-n) = g n) :
      ∑ n ∈ residues q, W n * g n = W 0 * g 0 + 2 * ∑ m ∈ Icc k q, W m * g m := by
    rw [residues, sum_Icc_of_even_eq_range (fun n ↦ by simp [heven, hg]),
      sum_range_eq_add_Ico _ (by lia), Ico_add_one_right_eq_Icc, two_nsmul, Nat.cast_zero,
      ← sum_subset (Icc_subset_Icc_left hk) fun m hm hm' ↦ ?_]
    · ring
    · simp only [mem_Icc, not_and, not_le] at hm hm'
      rw [hzero m (by simp; lia) (by simp; lia), zero_mul]
  refine ⟨fun m ↦ W m / W 0, fun m hm ↦ div_nonneg (hnonneg _ ?_) h0.le, div_pos hpos h0,
    fun f hf ↦ ?_⟩
  · simpa [mem_residues] using (mem_Icc.1 hm).2
  have h : ∑ n ∈ residues q, W n * dft q f n = ∑ n ∈ residues q, W n * f n :=
    (sum_mul_dft W f).trans (sum_congr rfl fun n hn ↦ by rw [heigen n hn])
  rw [hfold (dft q f) (dft_neg f), hfold f hf] at h
  simp only [div_mul_eq_mul_div, ← sum_div]
  field_simp
  linarith

/-- **The summation formula of a seed**: the weight `b + b̂` of `not_feasible_of_seed`
satisfies the hypotheses of `exists_summation_formula_of_certificate`, as in the proof of
Theorem 1.3 of the manuscript. -/
theorem exists_summation_formula_of_seed {q k : ℕ} (hk : 1 ≤ k) (b : ℤ → ℝ)
    (heven : ∀ n, b (-n) = b n) (hb : ∀ n ∈ residues q, 0 ≤ b n)
    (hdb : ∀ n ∈ residues q, 0 ≤ dft q b n) (hzero : ∀ n : ℤ, 1 ≤ |n| → |n| < k → b n = 0)
    (hdzero : ∀ n : ℤ, 1 ≤ |n| → |n| < k → dft q b n = 0) (hpos : 0 < b q) :
    ∃ a : ℕ → ℝ, (∀ m ∈ Icc k q, 0 ≤ a m) ∧ 0 < a q ∧ ∀ f : ℤ → ℝ, (∀ n, f (-n) = f n) →
      f 0 + 2 * ∑ m ∈ Icc k q, a m * f m = dft q f 0 + 2 * ∑ m ∈ Icc k q, a m * dft q f m :=
  exists_summation_formula_of_certificate hk (fun n ↦ b n + dft q b n)
    (fun n ↦ by rw [heven, dft_neg]) (fun n hn ↦ by rw [dft_add, dft_dft heven hn, add_comm])
    (fun n hn ↦ add_nonneg (hb n hn) (hdb n hn))
    (fun n h1 h2 ↦ by rw [hzero n h1 h2, hdzero n h1 h2, add_zero])
    (add_pos_of_pos_of_nonneg hpos (hdb q (by simp [mem_residues])))

set_option doc.verso true in
/-- The argument of the proof of Theorem 1.2. A summation formula as in Theorem 1.3, with sums
over $`k \le m \le q`, coefficients $`a(m) \ge 0` and $`a(q) > 0`, shows that no
$`f \in \mathscr A_-^{\mathrm{disc}}(q)` has $`k_-(f) \le k`: for a $`(-1)`-eigenfunction the two
sides are negatives of each other, so they vanish, while every term on the left is nonnegative and
the last one is positive. -/
@[blueprint "thm:negdiscexact.summation" (autoDeps := true)]
theorem not_feasible_of_summation_formula {q k : ℕ} (a : ℕ → ℝ)
    (hnonneg : ∀ m ∈ Icc k q, 0 ≤ a m) (hpos : 0 < a q)
    (hsum : ∀ f : ℤ → ℝ, (∀ n, f (-n) = f n) →
      f 0 + 2 * ∑ m ∈ Icc k q, a m * f m = dft q f 0 + 2 * ∑ m ∈ Icc k q, a m * dft q f m) :
    ¬ Feasible (-1) q k := by
  rw [feasible_iff_exists_eigenFeasible (Or.inr rfl)]
  rintro ⟨f, hf⟩
  have hd : ∑ m ∈ Icc k q, a m * dft q f m = -∑ m ∈ Icc k q, a m * f m := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun m hm ↦ by
      rw [hf.eigen m (by simpa [mem_residues] using (mem_Icc.1 hm).2), neg_one_mul, mul_neg]
  have h := hsum f hf.even
  rw [hf.eigen 0 (by simp [mem_residues]), hd] at h
  obtain hkq | hqk := le_or_gt k q
  · have hterm (m : ℕ) (hm : m ∈ Icc k q) : 0 ≤ a m * f m :=
      mul_nonneg (hnonneg m hm) (hf.tail m (by simpa using (mem_Icc.1 hm).1)
        (by simpa using (mem_Icc.1 hm).2))
    linarith [hf.origin, sum_pos' hterm ⟨q, mem_Icc.2 ⟨hkq, le_rfl⟩, mul_pos hpos hf.endpoint⟩]
  · -- For `q < k` both sums are empty, so the formula says `g(0) = ĝ(0)` for every even `g`.
    -- This fails for `g = f²`: `f(0) = 0` by `h`, while `ĝ(0) ≥ N^{-1/2} f(q)² > 0`.
    have hg := hsum (f * f) fun n ↦ by simp only [Pi.mul_apply, hf.even]
    simp only [Icc_eq_empty_of_lt hqk, sum_empty, mul_zero, add_zero, neg_zero, Pi.mul_apply]
      at h hg
    have : 0 < dft q (f * f) 0 := by
      rw [dft]
      simpa using mul_pos (mesh_pos q) (sum_pos' (fun n _ ↦ mul_self_nonneg (f n))
        ⟨q, by simp [mem_residues], mul_self_pos.2 hf.endpoint.ne'⟩)
    nlinarith

end SignUncertainty
