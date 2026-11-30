import OptimalFunctions.SignUncertainty.Defs
/-!
# The even DFT on `ℤ/(2q+1)`

Finite facts used throughout:

* `dft` is symmetric for the bilinear pairing (`sum_mul_dft`);
* on even vectors it is an involution (`dft_dft`);
* `|v̂(k)| ≤ (2q+1)^{-1/2} ∑ |v(n)|` (`abs_dft_le`);
* the eigenvector reduction (Proposition 2.3 of the manuscript): Problem 3.1 is equivalent to
  feasibility in the real even `s`-eigenspace (`feasible_iff_exists_eigenFeasible`);
* the link with the definitions of §1 on `ℤ/(2q+1)`: for even `v` the cosine form `dft` is
  `udft` (`udft_eq_dft`), vectors give the same feasibility (`feasible_iff_feasibleVec`), and
  `discConst` is the least `k` for which some vector is feasible (`discConst_eq`).
-/

open MeasureTheory Real Finset
open Informal
open scoped FourierTransform

namespace Research.SignUncertainty

variable {q : ℕ}

lemma mesh_pos (q : ℕ) : 0 < mesh q := inv_pos.2 <| by positivity

lemma mesh_sq (q : ℕ) : mesh q ^ 2 = (2 * q + 1 : ℝ)⁻¹ := by grind [mesh]

lemma mesh_mul_sqrt (q : ℕ) : mesh q * √(2 * q + 1) = 1 := inv_mul_cancel₀ <| by positivity

lemma mem_residues {n : ℤ} : n ∈ residues q ↔ |n| ≤ q := mem_Icc.trans abs_le.symm

lemma neg_mem_residues {n : ℤ} (h : n ∈ residues q) : -n ∈ residues q := by simp_all [mem_residues]

lemma dft_neg (v : ℤ → ℝ) (k : ℤ) : dft q v (-k) = dft q v k := by simp [dft, neg_div]

/-- The DFT matrix is symmetric for the bilinear pairing. -/
lemma sum_mul_dft (a b : ℤ → ℝ) :
    ∑ k ∈ residues q, a k * dft q b k = ∑ n ∈ residues q, dft q a n * b n := by
  simp only [dft, mul_sum, sum_mul]
  rw [sum_comm]
  ac_rfl

lemma abs_dft_le (v : ℤ → ℝ) (k : ℤ) : |dft q v k| ≤ mesh q * ∑ n ∈ residues q, |v n| := by
  rw [dft, abs_mul, abs_of_pos (mesh_pos q), mul_le_mul_iff_of_pos_left (mesh_pos q)]
  exact (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun _ _ =>
    (abs_mul _ _).trans_le <| mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

lemma dft_smul (c : ℝ) (v : ℤ → ℝ) (k : ℤ) : dft q (fun n => c * v n) k = c * dft q v k := by
  simp [dft, ← mul_sum, mul_assoc, mul_left_comm]

lemma dft_add (v w : ℤ → ℝ) (k : ℤ) : dft q (fun n => v n + w n) k = dft q v k + dft q w k := by
  simp [dft, add_mul, sum_add_distrib, mul_add]

/-- Reflection `n ↦ -n` permutes the centered residues. -/
lemma sum_residues_neg (g : ℤ → ℝ) : ∑ n ∈ residues q, g (-n) = ∑ n ∈ residues q, g n :=
  sum_equiv (.neg _) (by simp [mem_residues]) fun _ _ => rfl

/-- For even `v`, `dft` is the unitary DFT `(2q+1)^{-1/2} ∑_{n=-q}^{q} v(n) e^{-2πi nk/(2q+1)}`
used in §3.1 of the paper. -/
lemma dft_eq_complex {v : ℤ → ℝ} (hv : ∀ n, v (-n) = v n) (k : ℤ) :
    (dft q v k : ℂ) = (mesh q : ℂ) * ∑ n ∈ residues q,
      (v n : ℂ) * Complex.exp (((-(2 * π * n * k / (2 * q + 1)) : ℝ) : ℂ) * Complex.I) := by
  simpa [Complex.ext_iff, dft, hv, neg_div, neg_eq_self, (mesh_pos q).ne', -Complex.ofReal_neg,
    -Complex.ofReal_cos] using sum_residues_neg fun n => v n * sin (2 * π * n * k / (2 * q + 1))

/-- Reindexing a sum over `{-M, …, M}` as a sum over `{0, …, 2M}`. -/
lemma sum_Icc_neg_eq_sum_range (M : ℕ) (F : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, F k = ∑ t ∈ Finset.range (2 * M + 1), F ((t : ℤ) - M) := by
  grind [Int.Icc_eq_finset_map, Function.Embedding.trans_apply, Nat.castEmbedding_apply]

/-- Dirichlet kernel identity: `2 sin(θ/2) ∑_{k=-M}^{M} cos(kθ) = 2 sin((M+1/2)θ)`. -/
lemma two_sin_mul_sum_cos (M : ℕ) (θ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ k ∈ Finset.Icc (-(M : ℤ)) M, Real.cos (k * θ) =
      2 * Real.sin ((M + 1 / 2) * θ) := by
  rw [sum_Icc_neg_eq_sum_range, mul_assoc]
  convert congr(2 * $(sin_mul_sum_cos (2 * M + 1) θ (-(M * θ)))) using 5 <;> push_cast <;> ring_nf
  simp

/-- Orthogonality: `∑_{k=-q}^{q} cos(2π j k/(2q+1)) = 0` unless `2q+1 ∣ j`. -/
lemma sum_cos_eq_zero {j : ℤ} (hj : ¬ ((2 * q + 1 : ℤ) ∣ j)) :
    ∑ k ∈ residues q, Real.cos (2 * π * j * k / (2 * q + 1)) = 0 := by
  have h := two_sin_mul_sum_cos q (2 * π * j / (2 * q + 1))
  field_simp at h
  rwa [mul_comm π, sin_int_mul_pi, mul_eq_zero_iff_left <| sin_ne_zero_iff.2 fun n hn =>
    hj ⟨n, by rify; grind [pi_pos]⟩] at h

lemma card_residues (q : ℕ) : ((residues q).card : ℝ) = 2 * q + 1 :=
  mod_cast (Int.card_Icc _ _).trans <| by lia

lemma sum_cos_zero :
    ∑ k ∈ residues q, Real.cos (2 * π * ((0 : ℤ) : ℝ) * k / (2 * q + 1)) = 2 * q + 1 := by
  simp [card_residues]

/-- Orthogonality of products: for `|n|, |m| ≤ q`,
`∑_{k=-q}^{q} cos(2πnk/(2q+1)) cos(2πkm/(2q+1)) = (2q+1)/2 · ([n = m] + [n = -m])`. -/
lemma sum_cos_mul_cos {n m : ℤ} (hn : n ∈ residues q) (hm : m ∈ residues q) :
    ∑ k ∈ residues q,
        Real.cos (2 * π * n * k / (2 * q + 1)) * Real.cos (2 * π * k * m / (2 * q + 1)) =
      (2 * q + 1) / 2 * ((if n = m then 1 else 0) + (if n = -m then 1 else 0)) := by
  have hc (j : ℤ) (hj : |j| < 2 * q + 1) : ∑ k ∈ residues q, cos (2 * π * j * k / (2 * q + 1)) =
      if j = 0 then (2 * q + 1 : ℝ) else 0 := by
    split_ifs with h0
    exacts [h0 ▸ sum_cos_zero, sum_cos_eq_zero fun h => h0 (Int.eq_zero_of_abs_lt_dvd h hj)]
  convert congrArg₂ (fun a b => (a + b) / 2) (hc (n + m) ?_) (hc (n - m) ?_) using 1
  · rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun k _ => by push_cast [cos_add_cos]; ring_nf
  all_goals grind [mem_residues]

/-- The DFT is an involution on even vectors. -/
lemma dft_dft {v : ℤ → ℝ} (hv : ∀ n, v (-n) = v n) {m : ℤ} (hm : m ∈ residues q) :
    dft q (dft q v) m = v m := by
  simp +contextual only [dft, mul_assoc _ _ (cos _), sum_mul, ← mul_sum, sum_comm,
    sum_cos_mul_cos _ hm, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq']
  grind [mesh_sq, neg_mem_residues]

/-- Real even `s`-eigenvectors satisfying the constraints of Problem 3.1 with cutoff `k`;
the endpoint condition is only `f(q) > 0`, which positive rescaling turns into `f(q) ≥ 1`. -/
structure EigenFeasible (s : ℝ) (q k : ℕ) (f : ℤ → ℝ) : Prop where
  even : ∀ n, f (-n) = f n
  eigen : ∀ n ∈ residues q, dft q f n = s * f n
  origin : s * f 0 ≤ 0
  endpoint : 0 < f q
  tail : ∀ n : ℤ, (k : ℤ) ≤ |n| → |n| ≤ q → 0 ≤ f n

set_option doc.verso true in
/-- *Proposition 2.3* (eigenfunction reduction). For $`s = \pm 1` and $`k \ge 0`, some
$`f \in \mathscr A_s^{\mathrm{disc}}(q)` has $`k_s(f) \le k` if and only if some real even $`f`
has $`\hat f = sf`, $`sf(0) \le 0`, $`f(q) > 0`, and $`f(n) \ge 0` for $`k \le |n| \le q`. -/
@[blueprint "prop:eigen-reduction" (autoDeps := true)]
theorem feasible_iff_exists_eigenFeasible {s : ℝ} (hs : s = 1 ∨ s = -1) {k : ℕ} :
    FeasibleVec s q k ↔ ∃ f, EigenFeasible s q k f := by
  have hss := mul_self_eq_one_iff.2 hs
  refine ⟨fun ⟨v, hv, ht⟩ => ⟨fun n => 2⁻¹ * (v n + s * dft q v n),
    fun n => by rw [hv.even, dft_neg], fun n hn => by
      rw [dft_smul, dft_add, dft_smul, dft_dft hv.even hn]; linear_combination -dft q v n / 2 * hss,
    by nlinarith [hv.origin, hv.dft_origin], by linarith [hv.endpoint, hv.dft_endpoint],
    fun n hn hnq => mul_nonneg (by norm_num) ((ht n hn hnq).elim add_nonneg)⟩, fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨c, hc, h1⟩ : ∃ c, 0 < c ∧ c * f q = 1 :=
    ⟨_, inv_pos.2 hf.endpoint, inv_mul_cancel₀ hf.endpoint.ne'⟩
  have he n (hn : n ∈ residues q) : s * dft q (fun n => c * f n) n = c * f n := by
    rw [dft_smul, hf.eigen n hn]; linear_combination c * f n * hss
  refine ⟨fun n => c * f n, ⟨fun n => by rw [hf.even], by nlinarith [hf.origin], ?_, h1.ge,
    ((he q (by simp [residues])).trans h1).ge⟩, fun n hn hnq => ?_⟩
  · rw [dft_smul, hf.eigen 0 (by simp [residues])]; nlinarith [hf.origin]
  · simpa [he n (mem_residues.2 hnq)] using mul_nonneg hc.le (hf.tail n hn hnq)

lemma FeasibleVec.mono {s : ℝ} {k k' : ℕ} (h : FeasibleVec s q k) (hk : k ≤ k') :
    FeasibleVec s q k' :=
  h.imp fun _ => .imp_right fun ht n hn => ht n (hn.trans' (mod_cast hk))

/-! ### Functions on `ℤ/(2q+1)` and vectors on `ℤ` -/

/-- The representatives `-q, …, q` form a complete residue system modulo `2q + 1`. -/
lemma sum_residues_eq_sum_zmod {M : Type*} [AddCommMonoid M] (G : ZMod (2 * q + 1) → M) :
    ∑ n ∈ residues q, G n = ∑ j, G j := by
  refine sum_nbij (fun n => (n : ZMod (2 * q + 1))) (fun _ _ => mem_univ _) ?_ ?_ fun _ _ => rfl
  · intro a ha b hb hab
    simp only [residues, coe_Icc, Set.mem_Icc] at ha hb hab
    have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub a b _).1 hab)
      (by rw [abs_lt]; push_cast; omega)
    omega
  · intro j _
    obtain ⟨h1, h2⟩ := ZMod.valMinAbs_mem_Ioc j
    refine ⟨j.valMinAbs, ?_, by simp⟩
    simp only [residues, coe_Icc, Set.mem_Icc]
    push_cast at h1 h2
    omega

lemma valMinAbs_intCast {n : ℤ} (hn : n ∈ residues q) : (n : ZMod (2 * q + 1)).valMinAbs = n := by
  rw [residues, mem_Icc] at hn
  rw [ZMod.valMinAbs_spec]
  refine ⟨by simp, ?_, ?_⟩ <;> push_cast <;> omega

lemma valMinAbs_neg (j : ZMod (2 * q + 1)) : (-j).valMinAbs = -j.valMinAbs :=
  ZMod.valMinAbs_neg_of_ne_half (by omega)

lemma stdAddChar_intCast_mul (n k : ℤ) :
    (ZMod.stdAddChar (-((n : ZMod (2 * q + 1)) * (k : ZMod (2 * q + 1)))) : ℂ) =
      Complex.exp (((-(2 * π * n * k / (2 * q + 1))) : ℝ) * Complex.I) := by
  rw [← Int.cast_mul, ← Int.cast_neg, ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
  push_cast
  congr 1
  ring

/-- For even `v`, the cosine form `dft` is the transform `udft` of the function that `v` defines
on `ℤ/(2q+1)`. -/
theorem udft_eq_dft {v : ℤ → ℝ} (hv : ∀ n, v (-n) = v n) (k : ℤ) :
    udft q (fun j => (v j.valMinAbs : ℂ)) k = dft q v k := by
  rw [dft_eq_complex hv k, udft, Pi.smul_apply, ZMod.dft_apply, smul_eq_mul,
    ← sum_residues_eq_sum_zmod, mesh]
  push_cast
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [valMinAbs_intCast hn, smul_eq_mul, stdAddChar_intCast_mul, mul_comm]
  push_cast
  ring_nf

/-- For even `f` on `ℤ/(2q+1)`, the real part of `udft` is the cosine form of the vector of
values `n ↦ f(n)`. -/
lemma udft_re_eq_dft {f : ZMod (2 * q + 1) → ℝ} (hf : ∀ j, f (-j) = f j) (k : ℤ) :
    (udft q (fun j => (f j : ℂ)) k).re = dft q (fun n => f n) k := by
  have h := udft_eq_dft (q := q) (v := fun n : ℤ => f n) (fun n => by simp [hf]) k
  simp only [ZMod.coe_valMinAbs] at h
  rw [h, Complex.ofReal_re]

set_option doc.verso true in
/-- The definitions {uses "eqn:defAdiscsp"}[(1.5)] and {uses "eqn:def-disc-last-sign-change"}[(1.6)]
on $`\mathbb Z/N\mathbb Z` and their form for vectors give the same feasibility. A function $`f`
gives the vector $`n \mapsto f(n)`, and a vector $`v` gives the function that takes the value
$`v(n)` at the class of each representative $`n`. -/
@[blueprint "eqn:def-disc-last-sign-change.equiv" (autoDeps := true)]
theorem feasible_iff_feasibleVec {s : ℝ} {k : ℕ} : Feasible s q k ↔ FeasibleVec s q k := by
  constructor
  · rintro ⟨f, hf, ht⟩
    have hre := udft_re_eq_dft hf.even
    refine ⟨fun n => f n, ⟨fun n => by simp [hf.even], by simpa using hf.origin,
      by simpa [← hre] using hf.dft_origin, by simpa using hf.endpoint,
      by simpa [← hre] using hf.dft_endpoint⟩, fun n hn hnq => by simpa [← hre] using ht n hn hnq⟩
  · rintro ⟨v, hv, ht⟩
    have he : ∀ j : ZMod (2 * q + 1), v (-j).valMinAbs = v j.valMinAbs := fun j => by
      rw [valMinAbs_neg, hv.even]
    have hq : (q : ℤ) ∈ residues q := by simp [mem_residues]
    have h0 := udft_eq_dft (q := q) hv.even 0
    have hq' := udft_eq_dft (q := q) hv.even q
    rw [Int.cast_zero] at h0
    rw [Int.cast_natCast] at hq'
    refine ⟨fun j => v j.valMinAbs, ⟨he, ?_, ?_, ?_, ?_⟩, fun n hn hnq => ?_⟩
    · simpa using hv.origin
    · rw [h0, Complex.ofReal_re]
      exact hv.dft_origin
    · rw [← Int.cast_natCast, valMinAbs_intCast hq]
      exact hv.endpoint
    · rw [hq', Complex.ofReal_re]
      exact hv.dft_endpoint
    · dsimp only
      rw [udft_eq_dft hv.even n, Complex.ofReal_re, valMinAbs_intCast (mem_residues.2 hnq)]
      exact ht n hn hnq

/-- `discConst` is the least `k` for which some vector is feasible. -/
lemma discConst_eq {s : ℝ} : discConst s q = sInf {k | FeasibleVec s q k} := by
  simp only [discConst, feasible_iff_feasibleVec]

lemma discConst_le {s : ℝ} {k : ℕ} (h : FeasibleVec s q k) : discConst s q ≤ k := by
  rw [discConst_eq]
  exact Nat.sInf_le h

lemma le_discConst {s : ℝ} {k₀ m : ℕ} (h₀ : FeasibleVec s q k₀)
    (h : ∀ k, FeasibleVec s q k → m ≤ k) : m ≤ discConst s q := by
  rw [discConst_eq]
  exact le_csInf ⟨k₀, h₀⟩ h

lemma feasibleVec_discConst {s : ℝ} {k : ℕ} (h : FeasibleVec s q k) :
    FeasibleVec s q (discConst s q) := by
  rw [discConst_eq]
  exact Nat.sInf_mem (s := {k | FeasibleVec s q k}) ⟨k, h⟩

end Research.SignUncertainty
