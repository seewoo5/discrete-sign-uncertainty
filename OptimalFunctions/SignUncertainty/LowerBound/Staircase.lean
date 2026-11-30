import OptimalFunctions.SignUncertainty.Discrete.DFT
/-!
# The staircase interpolation and its exact identities

The step function (3.8) and Lemma 3.5 of the manuscript.

For a vector `f` on the centered residues and `Δ = (2q+1)^{-1/2}`, the zero-extended
staircase is `S_N f = ∑_{|n| ≤ q} f(n) 1_{cell n}`, where `cell n` is the open interval
`((n - 1/2)Δ, (n + 1/2)Δ)`, as in (3.8). Open cells make `S_N f` exactly even for even `f`; the
choice at cell boundaries does not matter otherwise.
-/

open MeasureTheory Real Finset Filter Topology
open Informal

namespace Research.SignUncertainty

variable {q : ℕ}

/-- The open cell `((n - 1/2)Δ, (n + 1/2)Δ)` around the sample point `nΔ`. -/
def cell (q : ℕ) (n : ℤ) : Set ℝ :=
  Set.Ioo ((n - 1 / 2) * mesh q) ((n + 1 / 2) * mesh q)

set_option doc.verso true in
/-- The step function (3.8), $`(S_N f)(x) = \sum_{|m| \le q} f(m)\,\mathbf 1_{I_{N,m}}(x)`, with the
open intervals $`I_{N,m} = ((m - \tfrac12)/\sqrt N, (m + \tfrac12)/\sqrt N)`. -/
@[blueprint "eqn:def-step-function" (autoDeps := true)]
noncomputable def stair (q : ℕ) (f : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ residues q, (cell q n).indicator (fun _ => f n) x

/-- A real even `s`-eigenvector with `s f(0) ≤ 0`, normalized by `Δ ∑ |f(n)| = 1`, as in the proof
of Proposition 3.4. -/
structure EigenNormalized (s : ℝ) (q : ℕ) (f : ℤ → ℝ) : Prop where
  even : ∀ n, f (-n) = f n
  eigen : ∀ n ∈ residues q, dft q f n = s * f n
  origin : s * f 0 ≤ 0
  norm : mesh q * ∑ n ∈ residues q, |f n| = 1

lemma measurableSet_cell (q : ℕ) (n : ℤ) : MeasurableSet (cell q n) :=
  measurableSet_Ioo

lemma volume_cell (q : ℕ) (n : ℤ) : volume (cell q n) = ENNReal.ofReal (mesh q) := by
  rw [cell, Real.volume_Ioo]; ring_nf

lemma cell_disjoint {n m : ℤ} (h : n ≠ m) : Disjoint (cell q n) (cell q m) := by
  obtain h | h : (n : ℝ) + 1 ≤ m ∨ (m : ℝ) + 1 ≤ n := mod_cast h.lt_or_gt
  all_goals exact Set.disjoint_left.2 fun x ⟨h1, h2⟩ ⟨h3, h4⟩ => by nlinarith [mesh_pos q]

lemma mem_cell_iff {n : ℤ} {x : ℝ} : x ∈ cell q n ↔ |x - n * mesh q| < mesh q / 2 := by
  grind [cell, abs_sub_lt_iff]

lemma neg_mem_cell_iff {n : ℤ} {x : ℝ} : -x ∈ cell q n ↔ x ∈ cell q (-n) := by
  grind [cell]

lemma stair_eq_of_mem {f : ℤ → ℝ} {n : ℤ} {x : ℝ} (hn : n ∈ residues q) (hx : x ∈ cell q n) :
    stair q f x = f n :=
  (Finset.sum_eq_single_of_mem n hn fun _ _ hb =>
    Set.indicator_of_notMem ((cell_disjoint hb.symm).notMem_of_mem_left hx) _).trans
      (Set.indicator_of_mem hx _)

lemma stair_eq_zero {f : ℤ → ℝ} {x : ℝ} (hx : ∀ n ∈ residues q, x ∉ cell q n) :
    stair q f x = 0 :=
  Finset.sum_eq_zero fun n hn => Set.indicator_of_notMem (hx n hn) _

lemma stair_neg {f : ℤ → ℝ} (hf : ∀ n, f (-n) = f n) (x : ℝ) : stair q f (-x) = stair q f x :=
  Eq.symm <| (sum_residues_neg _).symm.trans <| Finset.sum_congr rfl fun n _ =>
    Set.indicator_eq_indicator neg_mem_cell_iff.symm (hf n)

lemma measurable_stair (q : ℕ) (f : ℤ → ℝ) : Measurable (stair q f) :=
  Finset.measurable_sum _ fun n _ => measurable_const.indicator (measurableSet_cell q n)

lemma memLp_stair (q : ℕ) (f : ℤ → ℝ) (p : ENNReal) : MemLp (stair q f) p :=
  memLp_finsetSum _ fun n _ => memLp_indicator_const p (measurableSet_cell q n).nullMeasurableSet
    (f n) (.inr <| by simp [volume_cell])

lemma integrable_stair (q : ℕ) (f : ℤ → ℝ) : Integrable (stair q f) :=
  memLp_one_iff_integrable.1 (memLp_stair q f 1)

/-- `|f(n)| = |f̂(n)| ≤ Δ ∑ |f| = 1` for normalized eigenvectors (proof of Proposition 3.4). -/
lemma EigenNormalized.abs_le_one {s : ℝ} (hs : s = 1 ∨ s = -1) {f : ℤ → ℝ}
    (hf : EigenNormalized s q f) {n : ℤ} (hn : n ∈ residues q) : |f n| ≤ 1 := by
  simpa [hf.eigen n hn, abs_mul, (abs_eq zero_le_one).2 hs, hf.norm] using abs_dft_le (q := q) f n

/-- `|S_N f(x)| ≤ 1` for normalized eigenvectors: the sup-norm bound in the proof of
Proposition 3.4. -/
lemma EigenNormalized.abs_stair_le_one {s : ℝ} (hs : s = 1 ∨ s = -1) {f : ℤ → ℝ}
    (hf : EigenNormalized s q f) (x : ℝ) : |stair q f x| ≤ 1 := by
  grind [stair_eq_of_mem, stair_eq_zero, hf.abs_le_one hs]

/-- `∫ S_N f · ψ = ∑_n f(n) ∫_{cell n} ψ`. -/
lemma integral_stair_mul (f : ℤ → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∫ x, stair q f x * ψ x = ∑ n ∈ residues q, f n * ∫ x in cell q n, ψ x := by
  simp_rw [stair, Finset.sum_mul, ← Set.indicator_mul_left, integral_finsetSum _ fun n _ =>
    (integrable_indicator_iff (measurableSet_cell q n)).2
      ((hψ.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).const_mul _),
    integral_indicator (measurableSet_cell q _), integral_const_mul]

/-- The integral over a cell as an interval integral. -/
lemma setIntegral_cell (n : ℤ) (ψ : ℝ → ℝ) :
    ∫ x in cell q n, ψ x = ∫ x in ((n - 1 / 2) * mesh q)..((n + 1 / 2) * mesh q), ψ x := by
  rw [cell, intervalIntegral.integral_of_le (by nlinarith [mesh_pos q]),
    integral_Ioc_eq_integral_Ioo]

/-- `∫ S_N f = Δ ∑ f(n)`. -/
lemma integral_stair_eq_mesh_mul_sum (f : ℤ → ℝ) :
    ∫ x, stair q f x = mesh q * ∑ n ∈ residues q, f n := by
  simpa [measureReal_def, volume_cell, (mesh_pos q).le, Finset.mul_sum, mul_comm] using
    integral_stair_mul (q := q) f continuous_one

set_option doc.verso true in
/-- $`\lVert S_N f\rVert_1 = \Delta\sum_m |f(m)|`, which is (3.9). -/
lemma integral_abs_stair (f : ℤ → ℝ) : ∫ x, |stair q f x| = mesh q * ∑ n ∈ residues q, |f n| := by
  grind [stair_eq_of_mem, stair_eq_zero, =_ integral_stair_eq_mesh_mul_sum]

set_option doc.verso true in
/-- $`\int S_N f = \Delta\sum_m f(m) = \hat f(0)`, which is (3.10). -/
lemma integral_stair (f : ℤ → ℝ) : ∫ x, stair q f x = dft q f 0 := by
  simp [integral_stair_eq_mesh_mul_sum, dft]

/-- Exterior sign (proof of Proposition 3.4): `S_N f ≥ 0` on `|x| ≥ R` if `f` is nonnegative on
`k ≤ |n| ≤ q` for some `k ≤ R√N`. -/
lemma stair_nonneg_of_tail {f : ℤ → ℝ} {k : ℕ} {R : ℝ}
    (htail : ∀ n ∈ residues q, (k : ℤ) ≤ |n| → 0 ≤ f n) (hk : (k : ℝ) * mesh q ≤ R) {x : ℝ}
    (hx : R ≤ |x|) : 0 ≤ stair q f x :=
  Finset.sum_nonneg fun n hn => Set.indicator_apply_nonneg fun hxn => htail n hn <|
    not_lt.1 fun hlt => by
      nlinarith [mem_cell_iff.1 hxn, abs_sub_abs_le_abs_sub x (n * mesh q),
        abs_mul (n : ℝ) (mesh q), abs_of_pos (mesh_pos q), mesh_pos q,
        (by exact_mod_cast hlt : (|n| : ℝ) + 1 ≤ k)]

/-- `πξ ∫_a^b cos(2πxξ) dx = (sin(2πbξ) - sin(2πaξ))/2`, valid also for `ξ = 0`. -/
lemma mul_integral_cos (ξ a b : ℝ) :
    π * ξ * ∫ x in a..b, Real.cos (2 * π * x * ξ) =
      (Real.sin (2 * π * b * ξ) - Real.sin (2 * π * a * ξ)) / 2 := by
  rw [← integral_cos, ← intervalIntegral.mul_integral_comp_mul_right,
    ← intervalIntegral.mul_integral_comp_mul_left]
  ring

set_option doc.verso true in
/-- The Fourier transform (3.12) of the step function, multiplied out:
$$`\pi\xi\int S_N f(x)\cos(2\pi x\xi)\,dx = \sin(\pi\Delta\xi)\sum_m f(m)\cos(2\pi m\Delta\xi).` -/
lemma cos_transform_stair (f : ℤ → ℝ) (ξ : ℝ) :
    π * ξ * ∫ x, stair q f x * Real.cos (2 * π * x * ξ) =
      Real.sin (π * mesh q * ξ) * ∑ n ∈ residues q, f n * Real.cos (2 * π * (n * mesh q) * ξ) := by
  simp only [integral_stair_mul f (ψ := fun x => cos (2 * π * x * ξ)) (by fun_prop),
    setIntegral_cell, mul_sum, mul_left_comm (π * ξ), mul_integral_cos, sin_sub_sin]
  exact sum_congr rfl fun _ _ => by ring_nf

set_option doc.verso true in
/-- The sampled identity (3.13), in the form used for nonvanishing:
$`|f(m)| \le (\pi/2)\,\bigl|\int S_N f(x)\cos(2\pi xm\Delta)\,dx\bigr|` for normalized
eigenvectors and $`|m| \le q`. -/
lemma EigenNormalized.abs_le_cos_transform {s : ℝ} (hs : s = 1 ∨ s = -1) {f : ℤ → ℝ}
    (hf : EigenNormalized s q f) {m : ℤ} (hm : m ∈ residues q) :
    |f m| ≤ π / 2 * |∫ x, stair q f x * Real.cos (2 * π * x * (m * mesh q))| := by
  have habs : |s| = 1 := (abs_eq zero_le_one).2 hs
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [integral_stair, hf.eigen 0 hm, habs, le_mul_of_one_le_left, one_le_pi_div_two]
  have key : π * m / (2 * q + 1) * ∫ x, stair q f x * Real.cos (2 * π * x * (m * mesh q)) =
      Real.sin (π * m / (2 * q + 1)) * (s * f m) := by
    simp_rw [← hf.eigen m hm, dft, div_eq_mul_inv, ← mesh_sq]
    linear_combination (norm := ring_nf) mesh q * cos_transform_stair f (m * mesh q)
  have hJ := Real.mul_abs_le_abs_sin (x := π * m / (2 * q + 1)) <| by
    simp (disch := positivity) only [abs_div, abs_mul, abs_of_nonneg, div_le_iff₀]
    nlinarith [pi_pos, (by exact_mod_cast mem_residues.1 hm : |(m : ℝ)| ≤ q)]
  have h := congrArg abs key
  simp only [abs_mul, habs, one_mul, div_mul_eq_mul_div 2 π, div_le_iff₀ pi_pos] at h hJ
  nlinarith [abs_nonneg (f m), pi_pos, (by positivity : 0 < |π * m / (2 * q + 1)|)]

end Research.SignUncertainty
