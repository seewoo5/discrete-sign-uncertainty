import SignUncertainty.Discrete.Certificate
import SignUncertainty.Discrete.Tent
/-!
# Proposition A.1 and Conjecture 3.7 of Gonçalves–Oliveira e Silva–Ramos 2023

This file proves Proposition A.1 of the manuscript and deduces from it Conjecture 3.7 of
Gonçalves–Oliveira e Silva–Ramos 2023, `A₋^disc((ℓ² - 1)/2) = ℓ` for odd `ℓ ≥ 3`, which is also
the case `N = ℓ²` of Theorem 1.2. Let `ℓ = 2r + 1 ≥ 3` and `2q + 1 = N = ℓ²`. The explicit even
function `a` of Proposition A.1 (`sqWeight`) satisfies `â = a`, `a ≥ 0`, `a(n) = 0` for
`1 ≤ |n| ≤ ℓ - 2` and `a(q) > 0`. For an even `f` with `f̂ = -f` that is nonnegative on
`ℓ - 1 ≤ |n| ≤ q`, symmetry of the DFT gives `∑ a f = -∑ a f`, while the signs give
`∑ a f ≥ a(q) f(q) > 0`. So `(ℓ - 1, q)` is not `-1`-feasible, and the upper bound of
Proposition 4.1 gives equality.

* `comb ℓ c n = 1_{n ≡ c (mod ℓ)}` is the indicator `v_c` of a coset of `ℓℤ/ℓ²ℤ`.
* `dft_comb_cos`: the DFT of a modulated comb.
* `sqWeight`: the function `a` of Proposition A.1. It equals `X + X̂` for the explicit even
  function `X = sqX` (`sqWeight_eq`), so `â = a` follows since the DFT is an involution on even
  functions.

Gonçalves–Oliveira e Silva–Ramos 2023: F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos,
*New sign uncertainty principles*, Discrete Analysis 2023, arXiv:2003.10771v4.
-/

open Real Finset
open Informal

namespace SignUncertainty

/-! ### Combs and balanced digits -/

set_option doc.verso true in
/-- The coset indicator $`v_c(n) = \mathbf 1_{n \equiv c \pmod \ell}`, written $`v_r` in
Proposition A.1; here $`r` is reserved for $`(\ell - 1)/2`. -/
@[blueprint "prop:square-certificate.comb" (autoDeps := true)]
noncomputable def comb (ℓ : ℕ) (c n : ℤ) : ℝ :=
  if (ℓ : ℤ) ∣ n - c then 1 else 0

lemma comb_nonneg (ℓ : ℕ) (c n : ℤ) : 0 ≤ comb ℓ c n := ite_nonneg zero_le_one le_rfl

lemma comb_neg (ℓ : ℕ) (c n : ℤ) : comb ℓ c (-n) = comb ℓ (-c) n := by
  simp only [comb, ← neg_add', dvd_neg, sub_neg_eq_add]

lemma comb_of_dvd {ℓ : ℕ} {c n : ℤ} (h : (ℓ : ℤ) ∣ n - c) : comb ℓ c n = 1 := ite_eq_left h

lemma comb_of_not_dvd {ℓ : ℕ} {c n : ℤ} (h : ¬ (ℓ : ℤ) ∣ n - c) : comb ℓ c n = 0 := ite_eq_right h

set_option doc.verso true in
/-- Balanced base-$`\ell` digits: for $`\ell = 2r + 1` and $`q = r + \ell r`, the map
$`(i, j) \mapsto i + \ell j` is a bijection $`\{-r, \ldots, r\}^2 \to \{-q, \ldots, q\}`. -/
@[blueprint "prop:square-certificate.balanced-digits" (autoDeps := true)]
lemma sum_residues_eq_sum_digits {ℓ r q : ℕ} (hℓ : ℓ = 2 * r + 1) (hq : q = r + ℓ * r)
    (F : ℤ → ℝ) : ∑ n ∈ residues q, F n = ∑ i ∈ residues r, ∑ j ∈ residues r, F (i + ℓ * j) := by
  rw [← Finset.sum_product', eq_comm]
  have hℓ0 : (0 : ℤ) < ℓ := by lia
  refine Finset.sum_nbij' (fun p ↦ p.1 + ℓ * p.2) (fun n ↦ ((n + r) % ℓ - r, (n + r) / ℓ))
    ?_ ?_ ?_ (fun n _ ↦ by linarith [Int.emod_add_mul_ediv (n + r) ℓ]) fun _ _ ↦ rfl
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_product, mem_residues, abs_le] at h ⊢
    obtain ⟨⟨hi1, hi2⟩, hj1, hj2⟩ := h
    constructor <;> nlinarith
  · intro n hn
    simp only [Finset.mem_product, mem_residues, abs_le, Int.le_ediv_iff_mul_le hℓ0,
      Int.ediv_le_iff_le_mul hℓ0] at hn ⊢
    have := Int.emod_nonneg (n + r) hℓ0.ne'
    have := Int.emod_lt_of_pos (n + r) hℓ0
    lia
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_product, mem_residues, abs_le] at h
    obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := i + ℓ * j + r) (r := i + r) (q := j) hℓ0).2
      ⟨by ring, by lia, by lia⟩
    simp [h1, h2]

/-- Summing against the comb `v_c` of a digit `c` restricts the sum to the coset `c + ℓℤ`: at
balanced digits the comb detects the low digit, `v_c(i + ℓ j) = [i = c]`. -/
lemma sum_comb_mul_mul {ℓ r q : ℕ} (hℓ : ℓ = 2 * r + 1) (hq : q = r + ℓ * r) {c : ℤ}
    (hc : c ∈ residues r) (G H : ℤ → ℝ) :
    ∑ n ∈ residues q, comb ℓ c n * G n * H n =
      ∑ j ∈ residues r, G (c + ℓ * j) * H (c + ℓ * j) := by
  have hdig {i : ℤ} (hi : i ∈ residues r) (j : ℤ) :
      comb ℓ c (i + ℓ * j) = if i = c then 1 else 0 := by
    rw [mem_residues, abs_le] at hc hi
    simp only [comb, add_sub_right_comm, dvd_add_left (dvd_mul_right _ _)]
    refine if_congr ⟨fun hd ↦ ?_, by rintro rfl; simp⟩ rfl rfl
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by lia, by lia⟩))
  simp +contextual [sum_residues_eq_sum_digits hℓ hq, hdig, mul_assoc, Finset.sum_ite_irrel, hc]

/-- Orthogonality with a phase on `ℤ/(2r+1)`: `∑_{j=-r}^{r} cos(2πcj/(2r+1) + γ)` is
`(2r+1) cos γ` if `2r+1 ∣ c` and `0` otherwise. -/
lemma sum_residues_cos_add (r : ℕ) (c : ℤ) (γ : ℝ) :
    ∑ j ∈ residues r, Real.cos (2 * π * c * j / (2 * r + 1) + γ) =
      if (2 * r + 1 : ℤ) ∣ c then (2 * r + 1) * Real.cos γ else 0 := by
  have hsin : ∑ j ∈ residues r, Real.sin (2 * π * c * j / (2 * r + 1)) = 0 := by
    simpa [neg_div, neg_eq_self] using
      sum_residues_neg (q := r) fun j ↦ Real.sin (2 * π * c * j / (2 * r + 1))
  simp_rw [Real.cos_add, Finset.sum_sub_distrib, ← Finset.sum_mul, hsin, zero_mul, sub_zero]
  split_ifs with hc
  · obtain ⟨t, rfl⟩ := hc
    have h1 (j : ℤ) : Real.cos (2 * π * (((2 * r + 1) * t : ℤ) : ℝ) * j / (2 * r + 1)) = 1 :=
      (Real.cos_eq_one_iff _).2 ⟨t * j, by push_cast; field_simp⟩
    simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_residues]
  · rw [sum_cos_eq_zero hc, zero_mul]

/-! ### The DFT of modulated combs -/

set_option doc.verso true in
/-- The Fourier transform of a modulated coset indicator. For $`2q + 1 = \ell^2`, $`\ell = 2r + 1`,
and a digit $`c`, the transform of $`v_c(n)\cos(2\pi bn/\ell^2 + \varphi)` is
$$`\tfrac12\bigl(v_{-b}(m)\cos(2\pi cm/\ell^2 + 2\pi cb/\ell^2 + \varphi) +
v_b(m)\cos(2\pi cm/\ell^2 - 2\pi cb/\ell^2 - \varphi)\bigr).` -/
@[blueprint "prop:square-certificate.comb-fourier" (autoDeps := true)]
lemma dft_comb_cos {ℓ r q : ℕ} (hℓ : ℓ = 2 * r + 1) (hq : 2 * q + 1 = ℓ ^ 2) {c : ℤ}
    (hc : c ∈ residues r) (b : ℤ) (φ : ℝ) (m : ℤ) :
    dft q (fun n ↦ comb ℓ c n * Real.cos (2 * π * b * n / ℓ ^ 2 + φ)) m =
      (comb ℓ (-b) m * Real.cos (2 * π * c * m / ℓ ^ 2 + 2 * π * c * b / ℓ ^ 2 + φ) +
        comb ℓ b m * Real.cos (2 * π * c * m / ℓ ^ 2 - 2 * π * c * b / ℓ ^ 2 - φ)) / 2 := by
  have hq' : q = r + ℓ * r := by subst hℓ; lia
  have hN : 2 * (q : ℝ) + 1 = ℓ ^ 2 := by exact_mod_cast hq
  have hℓ' : (ℓ : ℝ) = 2 * r + 1 := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by rw [hℓ']; positivity
  have key (j : ℤ) : Real.cos (2 * π * b * ((c + ℓ * j : ℤ) : ℝ) / ℓ ^ 2 + φ) *
      Real.cos (2 * π * ((c + ℓ * j : ℤ) : ℝ) * m / (2 * q + 1)) =
      (Real.cos (2 * π * ((m - -b : ℤ) : ℝ) * j / (2 * r + 1) +
          (2 * π * c * m / ℓ ^ 2 + 2 * π * c * b / ℓ ^ 2 + φ)) +
        Real.cos (2 * π * ((m - b : ℤ) : ℝ) * j / (2 * r + 1) +
          (2 * π * c * m / ℓ ^ 2 - 2 * π * c * b / ℓ ^ 2 - φ))) / 2 := by
    conv_rhs => rw [Real.cos_add_cos, mul_assoc, mul_div_cancel_left₀ _ two_ne_zero, mul_comm]
    congr 2 <;> (simp only [hN, ← hℓ']; push_cast; field_simp; ring)
  have hℓz : (ℓ : ℤ) = 2 * r + 1 := by exact_mod_cast hℓ
  simp_rw [dft, sum_comb_mul_mul hℓ hq' hc, key, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_residues_cos_add, comb, hℓz, mesh, hN, Real.sqrt_sq hℓ0.le, ← hℓ']
  split_ifs <;> field_simp <;> ring

/-- The DFT of a coset indicator of a digit `c`: `v̂_c(m) = cos(2πcm/ℓ²) v_0(m)`, the cosine form
of `e^{-2πicm/ℓ²} v_0(m)`. -/
lemma dft_comb {ℓ r q : ℕ} (hℓ : ℓ = 2 * r + 1) (hq : 2 * q + 1 = ℓ ^ 2) {c : ℤ}
    (hc : c ∈ residues r) (m : ℤ) :
    dft q (comb ℓ c) m = comb ℓ 0 m * Real.cos (2 * π * c * m / ℓ ^ 2) := by
  simpa using dft_comb_cos hℓ hq hc 0 0 m

lemma dft_comb_add_comb_neg {ℓ r q : ℕ} (hℓ : ℓ = 2 * r + 1) (hq : 2 * q + 1 = ℓ ^ 2) {c : ℤ}
    (hc : c ∈ residues r) (m : ℤ) :
    dft q (fun n ↦ comb ℓ c n + comb ℓ (-c) n) m =
      2 * comb ℓ 0 m * Real.cos (2 * π * c * m / ℓ ^ 2) := by
  simp [dft_add, dft_comb hℓ hq hc, dft_comb hℓ hq (neg_mem_residues hc), neg_div, ← two_mul,
    mul_assoc]

/-- The DFT of the modulated `±r` combs in the function `u` of Proposition A.1: the two `r`-cosets
go to the two `±1`-cosets. -/
lemma dft_sqU {ℓ r q : ℕ} (hℓ : ℓ = 2 * r + 1) (hq : 2 * q + 1 = ℓ ^ 2) (m : ℤ) :
    dft q (fun n ↦ comb ℓ r n * Real.cos (2 * π * n / ℓ ^ 2 + π / ℓ ^ 2) +
        comb ℓ (-r) n * Real.cos (2 * π * n / ℓ ^ 2 - π / ℓ ^ 2)) m =
      comb ℓ 1 m * Real.cos (2 * π * r * m / ℓ ^ 2 - π / ℓ) +
        comb ℓ (-1) m * Real.cos (2 * π * r * m / ℓ ^ 2 + π / ℓ) := by
  have hr : (r : ℤ) ∈ residues r := by simp [mem_residues]
  have hℓ' : (ℓ : ℝ) = 2 * r + 1 := by exact_mod_cast hℓ
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by rw [hℓ']; positivity
  have h1 := dft_comb_cos hℓ hq hr 1 (π / ℓ ^ 2) m
  have h2 := dft_comb_cos hℓ hq (neg_mem_residues hr) 1 (-(π / ℓ ^ 2)) m
  simp only [Int.cast_one, mul_one, ← sub_eq_add_neg, Int.cast_neg, Int.cast_natCast] at h1 h2
  rw [dft_add, h1, h2, show π / ℓ = 2 * π * r / ℓ ^ 2 + π / ℓ ^ 2 by field_simp; rw [hℓ']]
  simp [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, neg_div]
  ring

/-! ### The certificate -/

/-- The even vector `X = (A + B) v₀ + B (v₁ + v₋₁) + u`, where `A = cos(π/ℓ)`, `B = cos(π/ℓ²)`
and `u(n) = v_r(n)(A - cos(π(2n+1)/ℓ²)) + v_{-r}(n)(A - cos(π(2n-1)/ℓ²))` is the function `u` of
Proposition A.1. Since `v̂₀ = v₀` and `(v₁ + v₋₁)^ = 2 cos(2πn/ℓ²) v₀`, the function `a` of
Proposition A.1 is `X + X̂`. -/
noncomputable def sqX (ℓ r : ℕ) (n : ℤ) : ℝ :=
  (Real.cos (π / ℓ) + Real.cos (π / ℓ ^ 2)) * comb ℓ 0 n +
      Real.cos (π / ℓ ^ 2) * (comb ℓ 1 n + comb ℓ (-1) n) +
    (Real.cos (π / ℓ) * (comb ℓ r n + comb ℓ (-r) n) -
      (comb ℓ r n * Real.cos (2 * π * n / ℓ ^ 2 + π / ℓ ^ 2) +
        comb ℓ (-r) n * Real.cos (2 * π * n / ℓ ^ 2 - π / ℓ ^ 2)))

set_option doc.verso true in
/-- The function $`a` of Proposition A.1, written on the cosets, with $`A = \cos(\pi/\ell)`,
$`B = \cos(\pi/\ell^2)` and $`r = (\ell - 1)/2`:
$$`\begin{aligned}
a(n) ={}& 2\bigl[A(1 + \cos(2\pi rn/\ell^2)) + B(1 + \cos(2\pi n/\ell^2))\bigr]\,v_0(n) \\
&+ [A - \cos(\pi(2n+1)/\ell^2)]\,v_r(n) + [A - \cos(\pi(2n-1)/\ell^2)]\,v_{-r}(n) \\
&+ [B - \cos(2\pi rn/\ell^2 - \pi/\ell)]\,v_1(n) + [B - \cos(2\pi rn/\ell^2 + \pi/\ell)]\,v_{-1}(n).
\end{aligned}` -/
@[blueprint "prop:square-certificate.function" (autoDeps := true)]
noncomputable def sqWeight (ℓ r : ℕ) (n : ℤ) : ℝ :=
  2 * comb ℓ 0 n * (Real.cos (π / ℓ) * (1 + Real.cos (2 * π * r * n / ℓ ^ 2)) +
      Real.cos (π / ℓ ^ 2) * (1 + Real.cos (2 * π * n / ℓ ^ 2))) +
    comb ℓ r n * (Real.cos (π / ℓ) - Real.cos (2 * π * n / ℓ ^ 2 + π / ℓ ^ 2)) +
    comb ℓ (-r) n * (Real.cos (π / ℓ) - Real.cos (2 * π * n / ℓ ^ 2 - π / ℓ ^ 2)) +
    comb ℓ 1 n * (Real.cos (π / ℓ ^ 2) - Real.cos (2 * π * r * n / ℓ ^ 2 - π / ℓ)) +
    comb ℓ (-1) n * (Real.cos (π / ℓ ^ 2) - Real.cos (2 * π * r * n / ℓ ^ 2 + π / ℓ))

set_option doc.verso true in
/-- The form in which Proposition A.1 defines $`a`,
$`a = 2(A + B)v_0 + B(v_1 + v_{-1} + 2\cos(2\pi n/\ell^2)v_0) + u + \hat u`. Since
$`\hat v_0 = v_0` and $`\widehat{v_1 + v_{-1}}(n) = 2\cos(2\pi n/\ell^2)v_0(n)`, this is
$`a = X + \hat X` with $`X = (A + B)v_0 + B(v_1 + v_{-1}) + u`. -/
@[blueprint "prop:square-certificate.decomposition" (autoDeps := true)]
lemma sqWeight_eq {ℓ r q : ℕ} (hℓ : ℓ = 2 * r + 1) (hr : 1 ≤ r) (hq : 2 * q + 1 = ℓ ^ 2)
    (n : ℤ) : sqWeight ℓ r n = sqX ℓ r n + dft q (sqX ℓ r) n := by
  have h0 : 0 ∈ residues r := by simp [mem_residues]
  have h1 : 1 ∈ residues r := by simp [mem_residues, hr]
  have hr' : (r : ℤ) ∈ residues r := by simp [mem_residues]
  have hsub (v w : ℤ → ℝ) : dft q (fun m ↦ v m - w m) n = dft q v n - dft q w n := by
    simp [dft, sub_mul, sum_sub_distrib, mul_sub]
  unfold sqX
  rw [dft_add, dft_add, dft_smul, dft_smul, hsub, dft_smul, dft_comb hℓ hq h0,
    dft_comb_add_comb_neg hℓ hq h1, dft_comb_add_comb_neg hℓ hq hr', dft_sqU hℓ hq]
  simp [sqWeight]
  ring

set_option doc.verso true in
/-- $`\hat a = a` on the residues. -/
lemma dft_sqWeight {ℓ r q : ℕ} (hℓ : ℓ = 2 * r + 1) (hr : 1 ≤ r) (hq : 2 * q + 1 = ℓ ^ 2)
    {m : ℤ} (hm : m ∈ residues q) : dft q (sqWeight ℓ r) m = sqWeight ℓ r m := by
  have hX (n : ℤ) : sqX ℓ r (-n) = sqX ℓ r n := by
    simp [sqX, comb_neg, neg_div, Real.cos_add, Real.cos_sub]
    ring
  rw [funext (sqWeight_eq hℓ hr hq), dft_add, dft_dft hX hm, add_comm]

set_option doc.verso true in
/-- Odd multiples of $`\pi/M` have cosine at most $`\cos(\pi/M)`: they stay at distance at least
$`\pi/M` from $`2\pi\mathbb{Z}`. -/
@[blueprint "prop:square-certificate.cos-odd-bound" (autoDeps := true)]
lemma cos_odd_le {M : ℕ} (hM : 0 < M) {t : ℤ} (ht : Odd t) :
    Real.cos (π * t / M) ≤ Real.cos (π / M) := by
  have hM' : (0 : ℤ) < 2 * M := by lia
  have e1 := Int.emod_nonneg (t + M) hM'.ne'
  have e2 := Int.emod_lt_of_pos (t + M) hM'
  have e3 := Int.emod_add_mul_ediv (t + M) (2 * M)
  obtain ⟨u, hu⟩ := ht
  set k := (t + M) / (2 * M)
  set s := (t + M) % (2 * M) - M with hs
  have hs1 : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast le_abs'.2 (by lia)
  have hsM : |(s : ℝ)| ≤ M := by exact_mod_cast abs_le.2 ⟨by lia, by lia⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hk : π * t / M = π * s / M + k * (2 * π) := by
    rw [show t = s + 2 * M * k by lia]; push_cast; field_simp
  rw [hk, Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos hMr]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    ((div_le_iff₀ hMr).2 (by nlinarith [Real.pi_pos])) (by gcongr; nlinarith [Real.pi_pos])

/-- A comb times `cos(π/M) - cos θ` is nonnegative when `θ` is an odd multiple of `π/M` on the
support of the comb. -/
lemma comb_mul_sub_cos_nonneg {ℓ M : ℕ} (hM : 0 < M) {c n : ℤ} {θ : ℝ}
    (h : (ℓ : ℤ) ∣ n - c → ∃ t : ℤ, Odd t ∧ θ = π * t / M) :
    0 ≤ comb ℓ c n * (Real.cos (π / M) - Real.cos θ) := by
  unfold comb
  split_ifs with hd
  · obtain ⟨t, ht, rfl⟩ := h hd
    simpa using cos_odd_le hM ht
  · simp

lemma comb_mul_eq_zero {ℓ : ℕ} {c n : ℤ} {x : ℝ} (h : (ℓ : ℤ) ∣ n - c → x = 0) :
    comb ℓ c n * x = 0 := by simpa [comb] using h

lemma cos_pi_div_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ Real.cos (π / x) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [div_pos Real.pi_pos (by linarith : (0 : ℝ) < x), Real.pi_pos])
    (div_le_div_of_nonneg_left Real.pi_pos.le two_pos hx)

set_option doc.verso true in
/-- Each coefficient of $`a` is nonnegative: every cosine is sampled at an odd multiple of
$`\pi/\ell` or of $`\pi/\ell^2`, so it is at most $`A` or $`B`. -/
@[blueprint "prop:square-certificate.nonneg" (autoDeps := true)]
lemma sqWeight_lines_nonneg {ℓ r : ℕ} (hℓ : ℓ = 2 * r + 1) (hr : 1 ≤ r) (n : ℤ) :
    0 ≤ 2 * comb ℓ 0 n * (Real.cos (π / ℓ) * (1 + Real.cos (2 * π * r * n / ℓ ^ 2)) +
      Real.cos (π / ℓ ^ 2) * (1 + Real.cos (2 * π * n / ℓ ^ 2))) ∧
    0 ≤ comb ℓ r n * (Real.cos (π / ℓ) - Real.cos (2 * π * n / ℓ ^ 2 + π / ℓ ^ 2)) ∧
    0 ≤ comb ℓ (-r) n * (Real.cos (π / ℓ) - Real.cos (2 * π * n / ℓ ^ 2 - π / ℓ ^ 2)) ∧
    0 ≤ comb ℓ 1 n * (Real.cos (π / ℓ ^ 2) - Real.cos (2 * π * r * n / ℓ ^ 2 - π / ℓ)) ∧
    0 ≤ comb ℓ (-1) n * (Real.cos (π / ℓ ^ 2) - Real.cos (2 * π * r * n / ℓ ^ 2 + π / ℓ)) := by
  have hℓ' : (ℓ : ℝ) = 2 * r + 1 := by exact_mod_cast hℓ
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (show 2 ≤ ℓ by lia)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := cos_pi_div_nonneg hℓ2
    have := cos_pi_div_nonneg (show (2 : ℝ) ≤ ℓ ^ 2 by nlinarith)
    have := neg_le_iff_add_nonneg'.1 (Real.neg_one_le_cos (2 * π * r * n / ℓ ^ 2))
    have := neg_le_iff_add_nonneg'.1 (Real.neg_one_le_cos (2 * π * n / ℓ ^ 2))
    have := comb_nonneg ℓ 0 n
    positivity
  · refine comb_mul_sub_cos_nonneg (by lia) fun ⟨j, hj⟩ ↦ ⟨2 * j + 1, odd_two_mul_add_one j, ?_⟩
    obtain rfl := eq_add_of_sub_eq' hj
    push_cast; field_simp; rw [hℓ']; ring
  · refine comb_mul_sub_cos_nonneg (by lia) fun ⟨j, hj⟩ ↦
      ⟨2 * (j - 1) + 1, odd_two_mul_add_one _, ?_⟩
    obtain rfl := eq_add_of_sub_eq' hj
    push_cast; field_simp; rw [hℓ']; ring
  · rw [← Nat.cast_pow]
    refine comb_mul_sub_cos_nonneg (pow_pos (by lia) 2) fun ⟨j, hj⟩ ↦
      ⟨2 * (r * ℓ * j - 1) + 1, odd_two_mul_add_one _, ?_⟩
    obtain rfl := eq_add_of_sub_eq' hj
    push_cast; field_simp; rw [hℓ']; ring
  · rw [← Nat.cast_pow]
    refine comb_mul_sub_cos_nonneg (pow_pos (by lia) 2) fun ⟨j, hj⟩ ↦
      ⟨2 * (r * ℓ * j) + 1, odd_two_mul_add_one _, ?_⟩
    obtain rfl := eq_add_of_sub_eq' hj
    push_cast; field_simp; rw [hℓ']; ring

lemma sqWeight_nonneg {ℓ r : ℕ} (hℓ : ℓ = 2 * r + 1) (hr : 1 ≤ r) (n : ℤ) : 0 ≤ sqWeight ℓ r n := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := sqWeight_lines_nonneg hℓ hr n
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg t1 t2) t3) t4) t5

set_option doc.verso true in
/-- $`a(n) = 0` for $`1 \le n \le \ell - 2`. Only $`n = r`, $`n = \ell - r` and $`n = 1` lie in a
supporting coset, and there the cosine factor vanishes. -/
lemma sqWeight_eq_zero {ℓ r : ℕ} (hℓ : ℓ = 2 * r + 1) {n : ℤ} (h1 : 1 ≤ n) (h2 : n ≤ ℓ - 2) :
    sqWeight ℓ r n = 0 := by
  have hℓ' : (ℓ : ℝ) = 2 * r + 1 := by exact_mod_cast hℓ
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by rw [hℓ']; positivity
  have small (x : ℤ) (hx : (ℓ : ℤ) ∣ x) (h1 : -(ℓ : ℤ) < x) (h2 : x < ℓ) : x = 0 :=
    Int.eq_zero_of_abs_lt_dvd hx (abs_lt.2 ⟨h1, h2⟩)
  rw [sqWeight, comb_of_not_dvd (c := -1) ?_, comb_mul_eq_zero (c := 1) ?_,
    comb_mul_eq_zero (c := -r) ?_, comb_mul_eq_zero (c := r) ?_, comb_of_not_dvd (c := 0) ?_]
  · ring
  · exact fun hd ↦ by linarith [small _ hd (by lia) (by lia)]
  · intro hd
    obtain rfl : n = r := by linarith [small _ hd (by lia) (by lia)]
    rw [sub_eq_zero]; congr 1; push_cast; field_simp; exact hℓ'
  · intro hd
    obtain rfl : n = r + 1 := by linarith [small _ (dvd_sub hd dvd_rfl) (by lia) (by lia)]
    rw [sub_eq_zero]; congr 1; push_cast; field_simp; rw [hℓ']; ring
  · intro hd
    obtain rfl : n = 1 := by linarith [small _ hd (by lia) (by lia)]
    rw [sub_eq_zero, ← Real.cos_neg]; congr 1; push_cast; field_simp; rw [hℓ']; ring
  · exact fun hd ↦ by linarith [small _ hd (by lia) (by lia)]

set_option doc.verso true in
/-- At $`q = r + \ell r` the $`v_r` term contributes $`A - \cos\pi = 1 + A`, so
$`a(q) \ge 1 + A > 0`. -/
lemma sqWeight_endpoint_pos {ℓ r q : ℕ} (hℓ : ℓ = 2 * r + 1) (hr : 1 ≤ r)
    (hq : 2 * q + 1 = ℓ ^ 2) : 0 < sqWeight ℓ r q := by
  obtain ⟨t1, -, t3, t4, t5⟩ := sqWeight_lines_nonneg hℓ hr q
  have hC := cos_pi_div_nonneg (show (2 : ℝ) ≤ ℓ by exact_mod_cast (show 2 ≤ ℓ by lia))
  have hqz : (q : ℤ) - r = ℓ * r := by subst hℓ; push_cast; lia
  have hN : 2 * (q : ℝ) + 1 = ℓ ^ 2 := by exact_mod_cast hq
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  rw [sqWeight, comb_of_dvd ⟨r, hqz⟩, show 2 * π * ((q : ℤ) : ℝ) / ℓ ^ 2 + π / ℓ ^ 2 = π by
    push_cast; field_simp; linear_combination hN, Real.cos_pi]
  linarith

/-! ### The pairing argument and Conjecture 3.7 of Gonçalves–Oliveira e Silva–Ramos 2023 -/

set_option doc.verso true in
/-- For $`2q + 1 = \ell^2` with $`\ell \ge 3`, no $`f \in \mathscr A_-^{\mathrm{disc}}(q)` has
$`k_-(f) \le \ell - 1`, by the {bpref "prop:square-certificate.criterion"}[pairing argument]
applied to $`a`. -/
@[blueprint "prop:square-certificate.lower-bound" (autoDeps := true)]
theorem not_feasible_square {ℓ q : ℕ} (hℓ : 3 ≤ ℓ) (hq : 2 * q + 1 = ℓ ^ 2) :
    ¬ Feasible (-1) q (ℓ - 1) := by
  obtain ⟨r, hr⟩ : Odd ℓ := (Nat.odd_pow_iff two_ne_zero).1 ⟨q, by lia⟩
  have hr1 : 1 ≤ r := by lia
  have hneg (n : ℤ) : sqWeight ℓ r (-n) = sqWeight ℓ r n := by
    simp [sqWeight, comb_neg, neg_div, Real.cos_add, Real.cos_sub]
    ring
  refine not_feasible_of_certificate (sqWeight ℓ r) (fun _ ↦ dft_sqWeight hr hr1 hq)
    (fun n _ ↦ sqWeight_nonneg hr hr1 n) (fun n h1 h2 ↦ ?_) (sqWeight_endpoint_pos hr hr1 hq)
  rcases abs_choice n with h | h
  · exact sqWeight_eq_zero hr (by lia) (by lia)
  · exact (hneg n).symm.trans <| sqWeight_eq_zero hr (by lia) (by lia)

set_option doc.verso true in
/-- $`\mathrm A_-^{\mathrm{disc}}(q) = \ell` when $`2q + 1 = \ell^2` with $`\ell \ge 3`, the case
$`N = \ell^2` of Theorem 1.2: the function $`a` gives the lower bound and Proposition 4.1 the upper
bound. -/
@[blueprint "prop:square-certificate.value" (autoDeps := true)]
theorem discConst_neg_square {ℓ q : ℕ} (hℓ : 3 ≤ ℓ) (hq : 2 * q + 1 = ℓ ^ 2) :
    discConst (-1) q = ℓ := by
  have hfeas : Feasible (-1) q ℓ := by
    simpa [show 2 * (q : ℝ) + 1 = ℓ ^ 2 by exact_mod_cast hq] using
      feasible_tent (show 3 ≤ q by nlinarith)
  exact le_antisymm (discConst_le hfeas) (le_discConst hfeas fun k hk ↦
    not_lt.1 fun hlt ↦ not_feasible_square hℓ hq (hk.mono (by lia)))

set_option doc.verso true in
/-- Conjecture 3.7 of Gonçalves–Oliveira e Silva–Ramos 2023, proved here from Proposition A.1 of
the manuscript: $`\mathrm A_-^{\mathrm{disc}}((\ell^2 - 1)/2) = \ell` for every odd $`\ell \ge 3`.
The conjecture is stated for integers $`\ell \ge 3`; $`(\ell^2 - 1)/2` is an integer exactly when
$`\ell` is odd. -/
@[blueprint "prop:square-certificate.conjecture-3-7" (autoDeps := true)]
theorem discConst_neg_sq_sub_one_div_two {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hodd : Odd ℓ) :
    discConst (-1) ((ℓ ^ 2 - 1) / 2) = ℓ :=
  discConst_neg_square hℓ <| by obtain ⟨r, rfl⟩ := hodd; ring_nf; lia

end SignUncertainty
