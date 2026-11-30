import OptimalFunctions.SignUncertainty.Discrete.SquareOrder
import OptimalFunctions.SignUncertainty.Discrete.UniformMinus.Params
import ForMathlib.Algebra.BigOperators.Intervals
import ForMathlib.RingTheory.RootsOfUnity.Complex
/-!
# The DFT of quotient trigonometric polynomials lifted to residue classes

Lemma 4.4 of the manuscript. Let `N = 2q + 1 = g N₀` and `Θ(s) = -2πts/N` (`angle`), so
`Θ(u + gk) - Θ(u) = -2πtk/N₀`. For a quotient mode `e^{imθ}` placed on the class `s ≡ u (mod g)`,
`N^{-1/2} ∑_{s ≡ u} e^{imΘ(s-u)} e^{-2πisn/N} = (N₀/√N) e^{-2πiun/N} [N₀ ∣ mt + n]`,
by the geometric sum over `ℤ/N₀`. With `t κ₀ ≡ -1` the condition is `m ≡ κ₀ n (mod N₀)`
(`QuotParams.dvd_mul_add_iff`).

The project's `dft` is the cosine transform, which is the DFT only for even vectors. A class lift
is not even, so the computation uses the complex DFT `cdft` and `dft v = Re (cdft v)` for real `v`.
-/

open Real Finset

namespace Research.SignUncertainty

variable {q : ℕ}

/-- The unitary complex DFT `(2q+1)^{-1/2} ∑_{s=-q}^{q} v(s) e^{-2πisn/(2q+1)}`. -/
noncomputable def cdft (q : ℕ) (v : ℤ → ℂ) (n : ℤ) : ℂ :=
  mesh q * ∑ s ∈ residues q, v s * Complex.exp (-(2 * π * s * n / (2 * q + 1) : ℝ) * Complex.I)

/-- The cosine-form `dft` of a real vector is the real part of its complex DFT. -/
lemma dft_eq_re_cdft (v : ℤ → ℝ) (n : ℤ) : dft q v n = (cdft q (fun s => (v s : ℂ)) n).re := by
  simp only [dft, cdft, Complex.re_ofReal_mul, Complex.re_sum, ← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma cdft_add (v w : ℤ → ℂ) (n : ℤ) :
    cdft q (fun s => v s + w s) n = cdft q v n + cdft q w n := by
  simp [cdft, add_mul, sum_add_distrib, mul_add]

lemma cdft_sum {ι : Type*} (S : Finset ι) (v : ι → ℤ → ℂ) (n : ℤ) :
    cdft q (fun s => ∑ i ∈ S, v i s) n = ∑ i ∈ S, cdft q (v i) n := by
  simpa [cdft, sum_mul, mul_sum] using sum_comm

lemma cdft_const_mul (c : ℂ) (v : ℤ → ℂ) (n : ℤ) :
    cdft q (fun s => c * v s) n = c * cdft q v n := by
  simp [cdft, mul_sum, mul_assoc, mul_left_comm]

/-- The cosine transform does not see reflection `s ↦ -s`. -/
lemma dft_comp_neg (v : ℤ → ℝ) (n : ℤ) : dft q (fun s => v (-s)) n = dft q v n := by
  rw [dft, dft, ← sum_residues_neg]
  simp [neg_div]

/-- The centered residues `-q, …, q` are a complete residue system modulo `2q + 1`. -/
lemma sum_residues_eq_sum_range {G : ℤ → ℂ} (hG : Function.Periodic G (2 * q + 1 : ℕ)) :
    ∑ s ∈ residues q, G s = ∑ k ∈ range (2 * q + 1), G k := by
  rw [← hG.sum_Ico_int (-q), residues, ← Ico_add_one_right_eq_Icc]
  congr 2
  lia

private lemma sum_range_mul_ite {g N₀ : ℕ} (hg : 0 < g) (f : ℕ → ℂ) :
    ∑ j ∈ range (g * N₀), (if g ∣ j then f j else 0) = ∑ k ∈ range N₀, f (g * k) := by
  rw [← sum_filter, ← sum_image fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hg hab]
  congr 1
  ext j
  simp only [mem_filter, mem_range, mem_image]
  exact ⟨fun ⟨hj, k, hk⟩ => ⟨k, Nat.lt_of_mul_lt_mul_left (hk ▸ hj), hk.symm⟩,
    fun ⟨k, hk, hj⟩ => ⟨hj ▸ Nat.mul_lt_mul_of_pos_left hk hg, hj ▸ dvd_mul_right _ _⟩⟩

/-- A sum against the comb `1_{s ≡ u (mod g)}` over the residues of `N = g N₀` is a sum over the
class representatives `u + gk`, `0 ≤ k < N₀`. -/
lemma sum_residues_comb_mul {g N₀ : ℕ} (hN : 2 * q + 1 = g * N₀) (u : ℤ) {G : ℤ → ℂ}
    (hG : Function.Periodic G (2 * q + 1 : ℕ)) :
    ∑ s ∈ residues q, (comb g u s : ℂ) * G s = ∑ k ∈ range N₀, G (u + g * k) := by
  have hg : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; lia)
  have hH : Function.Periodic (fun s => (comb g u s : ℂ) * G s) (2 * q + 1 : ℕ) := fun s => by
    simp only [hG s]
    simp only [hN, comb, Nat.cast_mul, add_sub_right_comm, dvd_add_left (dvd_mul_right _ _)]
  rw [sum_residues_eq_sum_range hH, ← hH.sum_Ico_int u, Int.Ico_eq_finset_map, sum_map,
    add_sub_cancel_left, Int.toNat_natCast, hN]
  simpa [comb, apply_ite Complex.ofReal, Int.natCast_dvd_natCast] using
    sum_range_mul_ite hg fun j : ℕ => G (u + j)

namespace UniformMinus

/-- The full-cycle angle `Θ(s) = -2πts/N`; on the class `s = u + gk`, `Θ(s - u)` is the quotient
angle `θ_k = -2πtk/N₀` of §4 of the manuscript. -/
noncomputable def angle (q : ℕ) (t : ℤ) (s : ℤ) : ℝ :=
  -(2 * π * t * s / (2 * q + 1))

lemma angle_neg (t s : ℤ) : angle q t (-s) = -angle q t s := by
  simp [angle, neg_div]

lemma angle_mul {g N₀ : ℕ} (hN : 2 * q + 1 = g * N₀) (t k : ℤ) :
    angle q t (g * k) = -(2 * π * t * k / N₀) := by
  rw [angle, show (2 * q + 1 : ℝ) = g * N₀ by exact_mod_cast hN, Int.cast_mul, Int.cast_natCast,
    mul_left_comm, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (by rintro rfl; lia))]

/-- **The DFT of one lifted quotient mode**: on `s ≡ u (mod g)`, the mode `e^{imΘ(s-u)}` has
complex DFT `(N₀/√N) e^{-2πiun/N} [N₀ ∣ mt + n]`. -/
lemma cdft_comb_exp {g N₀ : ℕ} (hN : 2 * q + 1 = g * N₀) (t u m n : ℤ) :
    cdft q (fun s => (comb g u s : ℂ) * Complex.exp (m * angle q t (s - u) * Complex.I)) n =
      N₀ * mesh q * Complex.exp (-(2 * π * u * n / (2 * q + 1) : ℝ) * Complex.I) *
        (if (N₀ : ℤ) ∣ m * t + n then 1 else 0) := by
  have hC : (2 * q + 1 : ℂ) = g * N₀ := by exact_mod_cast hN
  have hg : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; lia)
  have hN₀ : (N₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; lia)
  set E : ℤ → ℂ := fun s => Complex.exp (2 * π * Complex.I *
    ((-(m * t) * (s - u) - s * n : ℤ) : ℂ) / (2 * q + 1 : ℕ)) with hE_def
  have hE (s : ℤ) : (comb g u s : ℂ) * Complex.exp (m * angle q t (s - u) * Complex.I) *
      Complex.exp (-(2 * π * s * n / (2 * q + 1) : ℝ) * Complex.I) = comb g u s * E s := by
    rw [mul_assoc, ← Complex.exp_add, hE_def]
    congr 2
    push_cast [angle]
    ring
  have hEper : Function.Periodic E (2 * q + 1 : ℕ) := fun s =>
    Complex.exp_eq_exp_iff_exists_int.2 ⟨-(m * t) - n, by push_cast [hC]; field_simp; ring⟩
  have hEk (k : ℕ) : E (u + g * k) =
      Complex.exp (-(2 * π * u * n / (2 * q + 1) : ℝ) * Complex.I) *
        Complex.exp (2 * π * Complex.I * ((-(m * t + n) : ℤ) : ℂ) * k / N₀) := by
    rw [hE_def, ← Complex.exp_add]
    push_cast [hC]
    field_simp
    ring_nf
  simp only [cdft, hE, sum_residues_comb_mul hN u hEper, hEk, ← mul_sum,
    Complex.sum_range_exp_two_pi_mul_I, dvd_neg]
  split_ifs <;> ring

set_option doc.verso true in
/-- *Lemma 4.4.* Let $`N = 2q + 1 = gN_0`, $`\theta_k = -2\pi tk/N_0`, $`u \in \mathbb Z`, and let
$`F(\theta) = \sum_{|m| \le M} c_m e^{im\theta}` be a trigonometric polynomial, and let
$`v(n) = \mathbf 1_{g \mid n - u}\,F(\theta_{(n - u)/g})`. Then
$$`\hat v(n) = \frac{N_0}{\sqrt N}\,e^{-2\pi i un/N} \sum_{|m| \le M,\ N_0 \mid mt + n} c_m.`
The formalization writes $`\theta_{(n-u)/g} = -2\pi t(n - u)/N` and uses the complex DFT, since
$`v` is not even. -/
@[blueprint "lem:class-lift" (autoDeps := true)]
lemma cdft_comb_trig {g N₀ : ℕ} (hN : 2 * q + 1 = g * N₀) (t u : ℤ) {F : ℝ → ℂ} {c : ℤ → ℂ}
    {M : ℕ} (hF : ∀ θ, F θ = ∑ m ∈ Icc (-(M : ℤ)) M, c m * Complex.exp (m * θ * Complex.I))
    (n : ℤ) :
    cdft q (fun s => (comb g u s : ℂ) * F (angle q t (s - u))) n =
      N₀ * mesh q * Complex.exp (-(2 * π * u * n / (2 * q + 1) : ℝ) * Complex.I) *
        ∑ m ∈ Icc (-(M : ℤ)) M, if (N₀ : ℤ) ∣ m * t + n then c m else 0 := by
  simp only [hF, mul_sum, mul_left_comm (comb g u _ : ℂ), cdft_sum, cdft_const_mul,
    cdft_comb_exp hN]
  exact sum_congr rfl fun m _ => by split_ifs <;> ring

end UniformMinus

end Research.SignUncertainty
