import SignUncertainty.Defs
/-!
# The cosine form of the DFT on `ℤ/(2q+1)`

The definitions (1.4)–(1.7) concern functions on `ℤ/(2q+1)` and Mathlib's `ZMod.dft`, which is
complex-valued. The proofs write a function by its values `v(n)` at the representatives
`-q, …, q`, as a vector `v : ℤ → ℝ`, and use the cosine form `dft q v` of the transform (1.4).
Since the functions of the proofs are given by formulas in `n` (the tent of Proposition 4.1, the
discretization `D_N h` of (3.2), the step function (3.8), the seed of §4), and since all their
transforms are real, this avoids a cast to `ℤ/(2q+1)` and a real part at each step. For even `v`,
`dft q v` is `udft` of the function that `v` defines (`udft_eq_dft`).

Finite facts used throughout:

* `dft` is symmetric for the bilinear pairing (`sum_mul_dft`);
* on even vectors it is an involution (`dft_dft`);
* `|v̂(k)| ≤ (2q+1)^{-1/2} ∑ |v(n)|` (`abs_dft_le`);
* the eigenfunction reduction, Proposition 2.3 of the manuscript: some `f` in the class (1.5)
  has `k_s(f) ≤ k` if and only if a real even `s`-eigenfunction with the same sign conditions
  exists (`feasible_iff_exists_eigenFeasible`); the discrete problem (1.5)–(1.7) is Problem 3.1
  of Gonçalves–Oliveira e Silva–Ramos 2023.

Gonçalves–Oliveira e Silva–Ramos 2023: F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos,
*New sign uncertainty principles*, Discrete Analysis 2023, arXiv:2003.10771v4.
-/

open MeasureTheory Real Finset
open Informal
open scoped FourierTransform

namespace SignUncertainty

/-- The centered residues `{-q, …, q}` representing `ℤ/(2q+1)`. -/
def residues (q : ℕ) : Finset ℤ :=
  Icc (-(q : ℤ)) q

/-- The mesh `Δ = (2q+1)^{-1/2}`. -/
noncomputable def mesh (q : ℕ) : ℝ :=
  (√(2 * q + 1))⁻¹

set_option doc.verso true in
/-- The cosine form of the transform (1.4), for vectors $`v : \mathbb Z \to \mathbb R` read at the
representatives $`-q, \ldots, q`:
$$`\hat v(k) = \frac{1}{\sqrt N}\sum_{n=-q}^{q} v(n)\cos(2\pi nk/N).`
For even $`v` it is the transform {uses "eqn:dft"}[] of the function that $`v` defines on
$`\mathbb Z/N\mathbb Z` ({lit}`udft_eq_dft`). -/
@[blueprint "eqn:dft.cosine" (autoDeps := true)]
noncomputable def dft (q : ℕ) (v : ℤ → ℝ) (k : ℤ) : ℝ :=
  mesh q * ∑ n ∈ residues q, v n * Real.cos (2 * π * n * k / (2 * q + 1))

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
  exact (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun _ _ ↦
    (abs_mul _ _).trans_le <| mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

lemma dft_smul (c : ℝ) (v : ℤ → ℝ) (k : ℤ) : dft q (fun n ↦ c * v n) k = c * dft q v k := by
  simp [dft, ← mul_sum, mul_assoc, mul_left_comm]

lemma dft_add (v w : ℤ → ℝ) (k : ℤ) : dft q (fun n ↦ v n + w n) k = dft q v k + dft q w k := by
  simp [dft, add_mul, sum_add_distrib, mul_add]

/-- Reflection `n ↦ -n` permutes the centered residues. -/
lemma sum_residues_neg (g : ℤ → ℝ) : ∑ n ∈ residues q, g (-n) = ∑ n ∈ residues q, g n :=
  sum_equiv (.neg _) (by simp [mem_residues]) fun _ _ ↦ rfl

/-- Orthogonality: `∑_{k=-q}^{q} cos(2π j k/(2q+1)) = 0` unless `2q+1 ∣ j`, from the Dirichlet
kernel identity `2 sin(θ/2) ∑_{k=-q}^{q} cos(kθ) = 2 sin((q+1/2)θ)` at `θ = 2πj/(2q+1)`. -/
lemma sum_cos_eq_zero {j : ℤ} (hj : ¬ ((2 * q + 1 : ℤ) ∣ j)) :
    ∑ k ∈ residues q, Real.cos (2 * π * j * k / (2 * q + 1)) = 0 := by
  have h (θ : ℝ) :
      2 * sin (θ / 2) * ∑ k ∈ residues q, cos (k * θ) = 2 * sin ((q + 1 / 2) * θ) := by
    have hr (F : ℤ → ℝ) : ∑ k ∈ residues q, F k = ∑ t ∈ range (2 * q + 1), F (t - q) := by
      grind [residues, Int.Icc_eq_finset_map, Function.Embedding.trans_apply,
        Nat.castEmbedding_apply]
    rw [hr, mul_assoc]
    convert congr(2 * $(sin_mul_sum_cos (2 * q + 1) θ (-(q * θ)))) using 5 <;> push_cast <;>
      ring_nf
    simp
  replace h := h (2 * π * j / (2 * q + 1))
  field_simp at h
  rwa [mul_comm π, sin_int_mul_pi, mul_eq_zero_iff_left <| sin_ne_zero_iff.2 fun n hn ↦
    hj ⟨n, by rify; grind [pi_pos]⟩] at h

lemma card_residues (q : ℕ) : ((residues q).card : ℝ) = 2 * q + 1 :=
  mod_cast (Int.card_Icc _ _).trans <| by lia

/-- Orthogonality of products: for `|n|, |m| ≤ q`,
`∑_{k=-q}^{q} cos(2πnk/(2q+1)) cos(2πkm/(2q+1)) = (2q+1)/2 · ([n = m] + [n = -m])`. -/
lemma sum_cos_mul_cos {n m : ℤ} (hn : n ∈ residues q) (hm : m ∈ residues q) :
    ∑ k ∈ residues q,
        Real.cos (2 * π * n * k / (2 * q + 1)) * Real.cos (2 * π * k * m / (2 * q + 1)) =
      (2 * q + 1) / 2 * ((if n = m then 1 else 0) + (if n = -m then 1 else 0)) := by
  have hc (j : ℤ) (hj : |j| < 2 * q + 1) : ∑ k ∈ residues q, cos (2 * π * j * k / (2 * q + 1)) =
      if j = 0 then (2 * q + 1 : ℝ) else 0 := by
    split_ifs with h0
    · simp [h0, card_residues]
    · exact sum_cos_eq_zero fun h ↦ h0 (Int.eq_zero_of_abs_lt_dvd h hj)
  convert congrArg₂ (fun a b ↦ (a + b) / 2) (hc (n + m) ?_) (hc (n - m) ?_) using 1
  · rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun k _ ↦ by push_cast [cos_add_cos]; ring_nf
  all_goals grind [mem_residues]

/-- The DFT is an involution on even vectors. -/
lemma dft_dft {v : ℤ → ℝ} (hv : ∀ n, v (-n) = v n) {m : ℤ} (hm : m ∈ residues q) :
    dft q (dft q v) m = v m := by
  simp +contextual only [dft, mul_assoc _ _ (cos _), sum_mul, ← mul_sum, sum_comm,
    sum_cos_mul_cos _ hm, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq']
  grind [mesh_sq, neg_mem_residues]

/-! ### Functions on `ℤ/(2q+1)` and their vectors of values -/

/-- The representatives `-q, …, q` form a complete residue system modulo `2q + 1`. -/
lemma sum_residues_eq_sum_zmod {M : Type*} [AddCommMonoid M] (G : ZMod (2 * q + 1) → M) :
    ∑ n ∈ residues q, G n = ∑ j, G j := by
  refine sum_nbij (fun n ↦ (n : ZMod (2 * q + 1))) (fun _ _ ↦ mem_univ _) ?_ ?_ fun _ _ ↦ rfl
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

/-- For even `v`, the cosine form `dft` is the transform `udft` of the function that `v` defines
on `ℤ/(2q+1)`. -/
theorem udft_eq_dft {v : ℤ → ℝ} (hv : ∀ n, v (-n) = v n) (k : ℤ) :
    udft q (fun j ↦ v j.valMinAbs) k = dft q v k := by
  -- For even `v` the sine terms cancel, so `dft` is the sum with the exponential.
  have h : (dft q v k : ℂ) = mesh q * ∑ n ∈ residues q,
      v n * Complex.exp ((-(2 * π * n * k / (2 * q + 1)) : ℝ) * Complex.I) := by
    simpa [Complex.ext_iff, dft, hv, neg_div, neg_eq_self, (mesh_pos q).ne', -Complex.ofReal_neg,
      -Complex.ofReal_cos] using sum_residues_neg fun n ↦ v n * sin (2 * π * n * k / (2 * q + 1))
  rw [h, udft, Pi.smul_apply, ZMod.dft_apply, smul_eq_mul, ← sum_residues_eq_sum_zmod, mesh]
  push_cast
  congr 1
  refine sum_congr rfl fun n hn ↦ ?_
  rw [valMinAbs_intCast hn, smul_eq_mul, ← Int.cast_mul, ← Int.cast_neg, ZMod.stdAddChar_apply,
    ZMod.toCircle_intCast, mul_comm]
  push_cast
  ring_nf

/-- For even `f` on `ℤ/(2q+1)`, the real part of `udft` is the cosine form of the vector of
values `n ↦ f(n)`. -/
lemma udft_re_eq_dft {f : ZMod (2 * q + 1) → ℝ} (hf : ∀ j, f (-j) = f j) (k : ℤ) :
    (udft q f k).re = dft q (fun n ↦ f n) k := by
  have h := udft_eq_dft (q := q) (v := fun n ↦ f n) (fun n ↦ by simp [hf]) k
  simp only [ZMod.coe_valMinAbs] at h
  rw [h, Complex.ofReal_re]

/-! ### The eigenfunction reduction -/

/-- The right-hand side of Proposition 2.3, for the vector `f` of values at the representatives:
`f` is a real even `s`-eigenfunction of `dft` with `s f(0) ≤ 0`, `f(q) > 0` and `f(n) ≥ 0` for
`k ≤ |n| ≤ q`. Positive rescaling turns `f(q) > 0` into `f(q) ≥ 1`. -/
structure EigenFeasible (s : ℝ) (q k : ℕ) (f : ℤ → ℝ) : Prop where
  even : ∀ n, f (-n) = f n
  eigen : ∀ n ∈ residues q, dft q f n = s * f n
  origin : s * f 0 ≤ 0
  endpoint : 0 < f q
  tail : ∀ n : ℤ, k ≤ |n| → |n| ≤ q → 0 ≤ f n

set_option doc.verso true in
/-- *Proposition 2.3* (eigenfunction reduction). For $`s = \pm 1` and $`k \ge 0`, some
$`f \in \mathscr A_s^{\mathrm{disc}}(q)` has $`k_s(f) \le k` if and only if some real even $`f`
has $`\hat f = sf`, $`sf(0) \le 0`, $`f(q) > 0`, and $`f(n) \ge 0` for $`k \le |n| \le q`. Lean
writes the second $`f` by its values at the representatives $`-q, \ldots, q`. -/
@[blueprint "prop:eigen-reduction" (autoDeps := true)]
theorem feasible_iff_exists_eigenFeasible {s : ℝ} (hs : s = 1 ∨ s = -1) {k : ℕ} :
    Feasible s q k ↔ ∃ f, EigenFeasible s q k f := by
  have hss := mul_self_eq_one_iff.2 hs
  constructor
  · -- `(f + s f̂)/2` is an `s`-eigenfunction with the same sign conditions.
    rintro ⟨f, hf, ht⟩
    have hre := udft_re_eq_dft hf.even
    have hv (n : ℤ) : f ((-n : ℤ) : ZMod (2 * q + 1)) = f n := by simp [hf.even]
    have h0 : s * f ((0 : ℤ) : ZMod (2 * q + 1)) ≤ 0 := by simpa using hf.origin
    have hd0 : dft q (fun n ↦ f n) 0 ≤ 0 := by simpa [← hre] using hf.dft_origin
    have hq : 1 ≤ f ((q : ℤ) : ZMod (2 * q + 1)) := by simpa using hf.endpoint
    have hdq : 1 ≤ s * dft q (fun n ↦ f n) q := by simpa [← hre] using hf.dft_endpoint
    refine ⟨fun n ↦ 2⁻¹ * (f n + s * dft q (fun n ↦ f n) n), ⟨fun n ↦ by rw [hv, dft_neg],
      fun n hn ↦ ?_, ?_, by linarith, fun n hn hnq ↦ mul_nonneg (by norm_num)
        (add_nonneg (ht n hn hnq).1 (by simpa [← hre] using (ht n hn hnq).2))⟩⟩
    · rw [dft_smul, dft_add, dft_smul, dft_dft hv hn]
      linear_combination -dft q (fun n ↦ f n) n / 2 * hss
    · linear_combination (exp := 1) 2⁻¹ * h0 + 2⁻¹ * hd0 + 2⁻¹ * dft q (fun n ↦ f n) 0 * hss
  · -- Rescale so that `f(q) = 1`, and take the function on `ℤ/(2q+1)` with values `f(n)`.
    rintro ⟨f, hf⟩
    obtain ⟨c, hc, h1⟩ : ∃ c, 0 < c ∧ c * f q = 1 :=
      ⟨_, inv_pos.2 hf.endpoint, inv_mul_cancel₀ hf.endpoint.ne'⟩
    have hv (n : ℤ) : c * f (-n) = c * f n := by rw [hf.even]
    have hval {n : ℤ} (hn : |n| ≤ q) : f ((n : ZMod (2 * q + 1)).valMinAbs) = f n := by
      rw [valMinAbs_intCast (mem_residues.2 hn)]
    have hre {n : ℤ} (hn : |n| ≤ q) :
        (udft q (fun j ↦ c * f j.valMinAbs) n).re = c * (s * f n) := by
      rw [udft_eq_dft (v := fun n ↦ c * f n) hv, Complex.ofReal_re, dft_smul,
        hf.eigen n (mem_residues.2 hn)]
    have hq : |(q : ℤ)| ≤ q := by simp
    have h0 := hre (n := 0) (by simp)
    have hq' := hre hq
    rw [Int.cast_zero] at h0
    rw [Int.cast_natCast] at hq'
    refine ⟨fun j ↦ c * f j.valMinAbs, ⟨fun j ↦ ?_, ?_, ?_, ?_, ?_⟩, fun n hn hnq ↦ ?_⟩
    · rw [ZMod.valMinAbs_neg_of_ne_half (by omega), hf.even]
    · simpa using mul_nonpos_of_nonneg_of_nonpos hc.le hf.origin |>.trans_eq' (by ring)
    · rw [h0]; nlinarith [hf.origin]
    · rw [← Int.cast_natCast, hval hq]
      exact h1.ge
    · rw [hq', show s * (c * (s * f q)) = c * f q * (s * s) by ring, hss, mul_one, h1]
    · refine ⟨by simpa [hval hnq] using mul_nonneg hc.le (hf.tail n hn hnq), ?_⟩
      rw [hre hnq, show s * (c * (s * f n)) = c * f n * (s * s) by ring, hss, mul_one]
      exact mul_nonneg hc.le (hf.tail n hn hnq)

lemma Feasible.mono {s : ℝ} {k k' : ℕ} (h : Feasible s q k) (hk : k ≤ k') : Feasible s q k' :=
  h.imp fun _ ↦ .imp_right fun ht n hn ↦ ht n (hn.trans' (mod_cast hk))

lemma discConst_le {s : ℝ} {k : ℕ} (h : Feasible s q k) : discConst s q ≤ k :=
  Nat.sInf_le h

lemma le_discConst {s : ℝ} {k₀ m : ℕ} (h₀ : Feasible s q k₀)
    (h : ∀ k, Feasible s q k → m ≤ k) : m ≤ discConst s q :=
  le_csInf ⟨k₀, h₀⟩ h

lemma feasible_discConst {s : ℝ} {k : ℕ} (h : Feasible s q k) : Feasible s q (discConst s q) :=
  Nat.sInf_mem (s := {k | Feasible s q k}) ⟨k, h⟩

end SignUncertainty
