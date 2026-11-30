import OptimalFunctions.SignUncertainty.Discrete.DFT
/-!
# Periodization and the Poisson identity `D_N P_N f = P_N f̂`

For a function `φ` on `ℝ` the periodized samples are
`(P_N φ)(n) = ∑_{j ∈ ℤ} φ((n + jN)/√N)`, `N = 2q+1` (the discretization (3.2) of the
manuscript). Poisson summation gives `D_N P_N φ = P_N φ̂` (Proposition 3.2), proved here for real
even `φ`
whose Fourier transform is a real function `ψ`, both continuous with `O((1+x²)⁻¹)` decay.
-/

open MeasureTheory Real Finset Filter Topology
open Informal
open scoped FourierTransform

namespace Research.SignUncertainty

variable {q : ℕ}

set_option doc.verso true in
/-- The discretization (3.2) of a function $`h` on $`\mathbb R`,
$`(D_N h)(n) = \sum_{j \in \mathbb Z} h((n + jN)/\sqrt N)`. -/
@[blueprint "eqn:def-discretization" (autoDeps := true)]
noncomputable def period (q : ℕ) (φ : ℝ → ℝ) (n : ℤ) : ℝ :=
  ∑' j : ℤ, φ ((n + j * (2 * q + 1)) * mesh q)

/-- The decay bound `|φ(x)| ≤ C/(1+x²)`. -/
def Decay (φ : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ x, |φ x| ≤ C / (1 + x ^ 2)

/-- A real even `φ` whose Fourier transform is the real function `ψ`, both continuous and
`O((1+x²)⁻¹)`. -/
structure PoissonPair (φ ψ : ℝ → ℝ) : Prop where
  even : ∀ x, φ (-x) = φ x
  continuous_left : Continuous φ
  continuous_right : Continuous ψ
  fourier : ∀ ξ, 𝓕 (fun x => (φ x : ℂ)) ξ = ψ ξ
  decay_left : ∃ C, Decay φ C
  decay_right : ∃ C, Decay ψ C

/-- `Z = ∑_{j ∈ ℤ} j⁻²`, with the `j = 0` term equal to `0`. -/
noncomputable def zetaZ : ℝ :=
  ∑' j : ℤ, 1 / (j : ℝ) ^ 2

lemma zetaZ_nonneg : 0 ≤ zetaZ := tsum_nonneg fun _ => by positivity

/-- A decay constant is nonnegative (evaluate at `x = 0`). -/
lemma decay_nonneg {φ : ℝ → ℝ} {C : ℝ} (hφ : Decay φ C) : 0 ≤ C := by
  simpa using (abs_nonneg _).trans (hφ 0)

/-- A bound `‖f x‖ ≤ C/(1+(a+bx)²)` with `b ≠ 0` gives `f = O(|x|^{-2})` at infinity. -/
lemma isBigO_rpow_of_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {C a b : ℝ} (hb : b ≠ 0)
    (hf : ∀ x, ‖f x‖ ≤ C / (1 + (a + b * x) ^ 2)) :
    f =O[cocompact ℝ] fun x => |x| ^ (-2 : ℝ) := by
  refine .of_bound ((1 + a ^ 2) * C / b ^ 2) ?_
  filter_upwards [isCompact_singleton.compl_mem_cocompact] with x (hx : x ≠ 0)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg x), Real.rpow_two, sq_abs,
    le_mul_inv_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [(le_div_iff₀ (by positivity)).1 (hf x), norm_nonneg (f x),
    sq_nonneg (1 + a * (a + b * x))]

/-- Integer samples of an `O(|x|^{-2})` function are summable. -/
lemma summable_int_of_isBigO {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℝ → E}
    (hf : f =O[cocompact ℝ] fun x => |x| ^ (-2 : ℝ)) : Summable fun n : ℤ => f n :=
  summable_of_isBigO (summable_abs_int_rpow one_lt_two) (hf.comp_tendsto Int.tendsto_coe_cofinite)

/-- The triangle inequality for an alias `n + j(2q+1)`. -/
lemma abs_alias_sub_le (n j : ℤ) :
    |(j : ℝ)| * (2 * q + 1) - |(n : ℝ)| ≤ |(n : ℝ) + j * (2 * q + 1)| := by
  simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * q + 1), add_comm (n : ℝ)] using
    abs_sub_abs_le_abs_add (j * (2 * q + 1) : ℝ) n

/-- An alias `(n + jN)/√N`, `j ≠ 0`, of a centered residue is at distance `≥ |j|√N/2`. -/
lemma abs_alias_ge {n : ℤ} (hn : n ∈ residues q) (j : ℤ) :
    |j| * √(2 * q + 1) / 2 ≤ |(n + j * (2 * q + 1)) * mesh q| := by
  rw [abs_mul, abs_of_pos (mesh_pos q), Int.cast_abs, ← Real.div_sqrt, div_eq_mul_inv _ √_, ← mesh,
    ← mul_assoc, mul_div_right_comm, mul_le_mul_iff_left₀ (mesh_pos q)]
  obtain rfl | hj := eq_or_ne j 0
  · simp
  nlinarith [abs_alias_sub_le (q := q) n j, (mod_cast Int.one_le_abs hj : (1 : ℝ) ≤ |(j : ℝ)|),
    (mod_cast mem_residues.1 hn : |(n : ℝ)| ≤ q)]

/-- The decay bound `|φ((n + jN)/√N)| ≤ 4C/(N j²)` at an alias of a centered residue, `j ≠ 0`. -/
lemma abs_alias_le {φ : ℝ → ℝ} {C : ℝ} (hφ : Decay φ C) {n : ℤ} (hn : n ∈ residues q) (j : ℤ) :
    |φ ((n + j * (2 * q + 1)) * mesh q)| ≤
      (if j = 0 then |φ (n * mesh q)| else 4 * C / (2 * q + 1) * (1 / (j : ℝ) ^ 2)) := by
  split_ifs with hj
  · simp [hj]
  · have h := pow_le_pow_left₀ (by positivity) (abs_alias_ge hn j) 2
    rw [div_pow, mul_pow, Int.cast_abs, sq_abs, sq_abs, Real.sq_sqrt (by positivity)] at h
    refine (hφ _).trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [decay_nonneg hφ]

/-- The aliases `φ((n + jN)/√N)`, `j ∈ ℤ`, of a function with a decay bound are summable. -/
lemma summable_alias {φ : ℝ → ℝ} {C : ℝ} (hφ : Decay φ C) (q : ℕ) (n : ℤ) :
    Summable fun j : ℤ => φ ((n + j * (2 * q + 1)) * mesh q) :=
  summable_int_of_isBigO (f := fun x : ℝ => φ ((n + x * (2 * q + 1)) * mesh q))
    (isBigO_rpow_of_le (a := n * mesh q) (b := (2 * q + 1) * mesh q)
      (mul_pos (by positivity) (mesh_pos q)).ne' fun _ => (hφ _).trans_eq (by ring))

set_option doc.verso true in
/-- *Lemma 3.3.* If $`|\phi(x)| \le C/(1+x^2)`, then $`|D_N\phi(n) - \phi(n/\sqrt N)| \le AC/N` for
$`|n| \le q`, with an absolute constant $`A`. Lean proves it with $`A = 4\sum_{j \ne 0} j^{-2}`.
The paper's constant is $`\sum_{j \ne 0}(|j| - \tfrac12)^{-2} = \pi^2`. -/
@[blueprint "lem:discretize-error-decay" (autoDeps := true)]
lemma abs_period_sub_le {φ : ℝ → ℝ} {C : ℝ} (hφ : Decay φ C) {n : ℤ} (hn : n ∈ residues q) :
    |period q φ n - φ (n * mesh q)| ≤ 4 * C * zetaZ / (2 * q + 1) := by
  simpa [mul_div_right_comm, period, zetaZ] using
    (hasSum_ite_sub_hasSum (summable_alias hφ q n).hasSum 0).norm_le_of_bounded
      ((summable_one_div_int_pow.2 one_lt_two).hasSum.mul_left (4 * C / (2 * q + 1))) fun j => by
        have := abs_alias_le hφ hn j
        split_ifs at * <;> simp_all

/-- The periodization of an even function is even. -/
lemma period_neg {φ : ℝ → ℝ} (heven : ∀ x, φ (-x) = φ x) (n : ℤ) :
    period q φ (-n) = period q φ n :=
  (tsum_comp_neg _).symm.trans <| tsum_congr fun _ => by grind

/-- If `φ > 0` on `|x| ≥ R`, then `D_N φ(n) > 0` whenever `R ≤ |n|/√N`, `|n| ≤ q`. -/
lemma period_pos {φ : ℝ → ℝ} {C R : ℝ} (hφ : Decay φ C) (hpos : ∀ x, R ≤ |x| → 0 < φ x)
    {n : ℤ} (hn : n ∈ residues q) (hR : R ≤ |(n : ℝ)| * mesh q) : 0 < period q φ n := by
  have hterm (j : ℤ) : 0 < φ ((n + j * (2 * q + 1)) * mesh q) := hpos _ <| hR.trans <| by
    rw [abs_mul, abs_of_pos (mesh_pos q), mul_le_mul_iff_left₀ (mesh_pos q)]
    obtain rfl | hj := eq_or_ne j 0
    · simp
    nlinarith [abs_alias_sub_le (q := q) n j, (mod_cast Int.one_le_abs hj : (1 : ℝ) ≤ |(j : ℝ)|),
      (mod_cast mem_residues.1 hn : |(n : ℝ)| ≤ q)]
  exact (summable_alias hφ q n).tsum_pos (fun j => (hterm j).le) 0 (hterm 0)

/-- Every integer is uniquely `n + j(2q+1)` with `n` a centered residue. -/
lemma alias_bijective (q : ℕ) :
    Function.Bijective fun p : residues q × ℤ => (p.1 : ℤ) + p.2 * (2 * q + 1) := by
  have hN : (0 : ℤ) < 2 * q + 1 := by lia
  refine Function.bijective_iff_has_inverse.2 ⟨fun m => ⟨⟨(m + q) % (2 * q + 1) - q, ?_⟩,
    (m + q) / (2 * q + 1)⟩, fun ⟨⟨n, hn⟩, j⟩ => ?_, fun m => ?_⟩
  · grind [mem_residues, abs_le, Int.emod_nonneg (m + q) hN.ne', Int.emod_lt_of_pos (m + q) hN]
  · simp only [Prod.ext_iff, Subtype.ext_iff, sub_eq_iff_eq_add]
    rw [and_comm, Int.ediv_emod_unique hN]
    grind [mem_residues, abs_le]
  · linear_combination Int.emod_add_mul_ediv (m + q) (2 * q + 1)

/-- Regrouping a summable series over `ℤ` by centered residue classes mod `2q+1`. -/
lemma tsum_eq_sum_residues {f : ℤ → ℝ} (hf : Summable f) :
    ∑' m, f m = ∑ n ∈ residues q, ∑' j : ℤ, f (n + j * (2 * q + 1)) :=
  (Equiv.tsum_eq _ f).symm.trans <|
    ((Equiv.ofBijective _ (alias_bijective q)).summable_iff.2 hf).tsum_prod.trans <|
      Finset.tsum_subtype _ fun n => ∑' j : ℤ, f (n + j * (2 * q + 1))

set_option doc.verso true in
/-- *Proposition 3.2.* Let $`h` be continuous with $`|h(x)| + |\hat h(x)| \le C/(1+x^2)`. Then
$`\widehat{D_N h} = D_N \hat h`. Lean assumes $`h` real and even, because its discrete Fourier
transform is the cosine form, and states the decay as two bounds $`|h(x)| \le C/(1+x^2)` and
$`|\hat h(x)| \le C'/(1+x^2)`, which is equivalent. -/
@[blueprint "prop:discretize-fourier-equiv" (autoDeps := true)]
theorem dft_period {φ ψ : ℝ → ℝ} (h : PoissonPair φ ψ) (q : ℕ) (k : ℤ) :
    dft q (period q φ) k = period q ψ k := by
  obtain ⟨-, hφ, -, hF, ⟨C, hC⟩, C', hC'⟩ := h
  have hΔ := mesh_pos q
  set G : ℝ → ℂ := fun x => ((mesh q * φ (x * mesh q) : ℝ) : ℂ) *
    Complex.exp (↑(-2 * π * x * k / (2 * q + 1)) * Complex.I) with hG
  have hGO : G =O[cocompact ℝ] fun x => |x| ^ (-2 : ℝ) :=
    isBigO_rpow_of_le (C := mesh q * C) (a := 0) hΔ.ne' fun x => by
      rw [hG, norm_mul, Complex.norm_exp_ofReal_mul_I]
      simpa [abs_of_pos hΔ, mul_div_assoc, mul_comm x, hΔ] using hC (x * mesh q)
  have hFG (w : ℝ) : 𝓕 G w = ψ ((k + w * (2 * q + 1)) * mesh q) := by
    simp only [← hF, Real.fourier_real_eq_integral_exp_smul]
    refine .trans ?_ (smul_inv_smul₀ hΔ.ne' _)
    rw [← abs_of_pos (inv_pos.2 hΔ), ← Measure.integral_comp_mul_right, ← integral_smul]
    congr 1 with v
    rw [show -2 * π * (v * mesh q) * ((k + w * (2 * q + 1)) * mesh q) =
      -2 * π * v * w + -2 * π * v * k / (2 * q + 1) by grind [mesh_sq]]
    push_cast [hG, add_mul, Complex.exp_add, Complex.real_smul]
    ring
  have hs := Complex.hasSum_re (summable_int_of_isBigO hGO).hasSum
  have hP : (∑' n : ℤ, G n).re = period q ψ k := by
    simpa [hFG, period, ← Complex.ofReal_tsum] using congr_arg Complex.re
      (Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (by fun_prop) one_lt_two hGO
        (by simpa [hFG] using summable_alias hC' q k) 0)
  rw [← hP, ← hs.tsum_eq, tsum_eq_sum_residues (q := q) hs.summable]
  simp only [dft, period, mul_sum, ← tsum_mul_right, ← tsum_mul_left, hG, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  refine sum_congr rfl fun n _ => tsum_congr fun j => ?_
  rw [← cos_neg, ← cos_add_int_mul_two_pi _ (-(j * k))]
  push_cast
  grind

end Research.SignUncertainty
