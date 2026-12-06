import SignUncertainty.Discrete.DFT
/-!
# The staircase interpolation and its exact identities

The step function (3.8) and Lemma 3.5 of the manuscript, and the discrete Fourier identity with its
rounding error that the proof of Proposition 3.4 uses to show that the limit is not zero
(`dft_eq_integral_stair`, `EigenNormalized.abs_stair_le`).

For a function `f` on the centered residues and `Δ = (2q+1)^{-1/2}`, the zero-extended
staircase is `S_N f = ∑_{|m| ≤ q} f(m) 1_{cell m}`, where `cell m` is the open interval
`I_{N,m} = ((m - 1/2)Δ, (m + 1/2)Δ)`, as in (3.8). Open cells make `S_N f` exactly even for even
`f`; the choice at cell boundaries does not matter otherwise.
-/

open MeasureTheory Real Finset Filter Topology
open Informal

namespace SignUncertainty

variable {q : ℕ}

/-- The open cell `((n - 1/2)Δ, (n + 1/2)Δ)` around the sample point `nΔ`. -/
noncomputable def cell (q : ℕ) (n : ℤ) : Set ℝ :=
  Set.Ioo ((n - 1 / 2) * mesh q) ((n + 1 / 2) * mesh q)

set_option doc.verso true in
/-- The step function (3.8), $`(S_N f)(x) = \sum_{|m| \le q} f(m)\,\mathbf 1_{I_{N,m}}(x)`, with the
open intervals $`I_{N,m} = ((m - \tfrac12)/\sqrt N, (m + \tfrac12)/\sqrt N)`. -/
@[blueprint "eqn:def-step-function" (autoDeps := true)]
noncomputable def stair (q : ℕ) (f : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ residues q, (cell q m).indicator (fun _ ↦ f m) x

/-- A real even `s`-eigenfunction with `s f(0) ≤ 0`, normalized by `Δ ∑ |f(n)| = 1`, as in the proof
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

lemma mem_cell_iff {n : ℤ} {x : ℝ} : x ∈ cell q n ↔ |x - n * mesh q| < mesh q / 2 := by
  grind [cell, abs_sub_lt_iff]

lemma stair_eq_of_mem {f : ℤ → ℝ} {n : ℤ} {x : ℝ} (hn : n ∈ residues q) (hx : x ∈ cell q n) :
    stair q f x = f n := by
  refine (Finset.sum_eq_single_of_mem n hn fun m _ hmn ↦ Set.indicator_of_notMem ?_ _).trans
    (Set.indicator_of_mem hx _)
  -- the cells are disjoint
  obtain ⟨h1, h2⟩ := hx
  obtain h | h : (m : ℝ) + 1 ≤ n ∨ (n : ℝ) + 1 ≤ m := mod_cast hmn.lt_or_gt
  all_goals exact fun ⟨h3, h4⟩ ↦ by nlinarith [mesh_pos q]

lemma stair_eq_zero {f : ℤ → ℝ} {x : ℝ} (hx : ∀ n ∈ residues q, x ∉ cell q n) :
    stair q f x = 0 :=
  Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem (hx n hn) _

lemma stair_neg {f : ℤ → ℝ} (hf : ∀ n, f (-n) = f n) (x : ℝ) : stair q f (-x) = stair q f x :=
  Eq.symm <| (sum_residues_neg _).symm.trans <| Finset.sum_congr rfl fun n _ ↦
    Set.indicator_eq_indicator (by grind [cell]) (hf n)

lemma memLp_stair (q : ℕ) (f : ℤ → ℝ) (p : ENNReal) : MemLp (stair q f) p :=
  memLp_finsetSum _ fun n _ ↦ memLp_indicator_const p (measurableSet_cell q n).nullMeasurableSet
    (f n) (.inr <| by simp [volume_cell])

lemma integrable_stair (q : ℕ) (f : ℤ → ℝ) : Integrable (stair q f) :=
  memLp_one_iff_integrable.1 (memLp_stair q f 1)

/-- `|S_N f(x)| ≤ 1` for normalized eigenfunctions: the sup-norm bound in the proof of
Proposition 3.4, from `|f(n)| = |f̂(n)| ≤ Δ ∑ |f| = 1`. -/
lemma EigenNormalized.abs_stair_le_one {s : ℝ} (hs : s = 1 ∨ s = -1) {f : ℤ → ℝ}
    (hf : EigenNormalized s q f) (x : ℝ) : |stair q f x| ≤ 1 := by
  have h (n : ℤ) (hn : n ∈ residues q) : |f n| ≤ 1 := by
    simpa [hf.eigen n hn, abs_mul, (abs_eq zero_le_one).2 hs, hf.norm] using abs_dft_le (q := q) f n
  grind [stair_eq_of_mem, stair_eq_zero]

/-- `∫ S_N f · ψ = ∑_n f(n) ∫_{cell n} ψ`. -/
lemma integral_stair_mul (f : ℤ → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∫ x, stair q f x * ψ x = ∑ n ∈ residues q, f n * ∫ x in cell q n, ψ x := by
  simp_rw [stair, Finset.sum_mul, ← Set.indicator_mul_left, integral_finsetSum _ fun n _ ↦
    (integrable_indicator_iff (measurableSet_cell q n)).2
      ((hψ.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).const_mul _),
    integral_indicator (measurableSet_cell q _), integral_const_mul]

/-- `∫ S_N f = Δ ∑ f(n)`. -/
lemma integral_stair_eq_mesh_mul_sum (f : ℤ → ℝ) :
    ∫ x, stair q f x = mesh q * ∑ n ∈ residues q, f n := by
  simpa [measureReal_def, volume_cell, (mesh_pos q).le, Finset.mul_sum, mul_comm] using
    integral_stair_mul (q := q) f continuous_one

set_option doc.verso true in
/-- $`\lVert S_N f\rVert_1 = \Delta\sum_m |f(m)|`, which is (3.9). -/
lemma integral_abs_stair (f : ℤ → ℝ) : ∫ x, |stair q f x| = mesh q * ∑ m ∈ residues q, |f m| := by
  grind [stair_eq_of_mem, stair_eq_zero, =_ integral_stair_eq_mesh_mul_sum]

set_option doc.verso true in
/-- $`\int S_N f = \Delta\sum_m f(m) = \hat f(0)`, which is (3.10). -/
lemma integral_stair (f : ℤ → ℝ) : ∫ x, stair q f x = dft q f 0 := by
  simp [integral_stair_eq_mesh_mul_sum, dft]

/-- Exterior sign (proof of Proposition 3.4): `S_N f ≥ 0` on `|x| ≥ R` if `f` is nonnegative on
`k ≤ |n| ≤ q` for some `k ≤ R√N`. -/
lemma stair_nonneg_of_tail {f : ℤ → ℝ} {k : ℕ} {R : ℝ}
    (htail : ∀ n ∈ residues q, (k : ℤ) ≤ |n| → 0 ≤ f n) (hk : k * mesh q ≤ R) {x : ℝ}
    (hx : R ≤ |x|) : 0 ≤ stair q f x :=
  Finset.sum_nonneg fun n hn ↦ Set.indicator_apply_nonneg fun hxn ↦ htail n hn <|
    not_lt.1 fun hlt ↦ by
      nlinarith [mem_cell_iff.1 hxn, abs_sub_abs_le_abs_sub x (n * mesh q),
        abs_mul (n : ℝ) (mesh q), abs_of_pos (mesh_pos q), mesh_pos q,
        (by exact_mod_cast hlt : (|n| : ℝ) + 1 ≤ k)]

set_option doc.verso true in
/-- The Fourier transform (3.12) of the step function, multiplied out:
$$`\pi\xi\int S_N f(x)\cos(2\pi x\xi)\,dx = \sin(\pi\Delta\xi)\sum_m f(m)\cos(2\pi m\Delta\xi).` -/
lemma cos_transform_stair (f : ℤ → ℝ) (ξ : ℝ) :
    π * ξ * ∫ x, stair q f x * Real.cos (2 * π * x * ξ) =
      Real.sin (π * mesh q * ξ) * ∑ m ∈ residues q, f m * Real.cos (2 * π * (m * mesh q) * ξ) := by
  -- on a cell `(a, b)`, `πξ ∫_a^b cos(2πxξ) dx = (sin(2πbξ) - sin(2πaξ))/2`, also for `ξ = 0`
  have hcell (n : ℤ) : π * ξ * ∫ x in cell q n, cos (2 * π * x * ξ) =
      (sin (2 * π * ((n + 1 / 2) * mesh q) * ξ) -
        sin (2 * π * ((n - 1 / 2) * mesh q) * ξ)) / 2 := by
    rw [← integral_cos, ← intervalIntegral.mul_integral_comp_mul_right,
      ← intervalIntegral.mul_integral_comp_mul_left, cell, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by nlinarith [mesh_pos q])]
    ring
  simp only [integral_stair_mul f (ψ := fun x ↦ cos (2 * π * x * ξ)) (by fun_prop), mul_sum,
    mul_left_comm (π * ξ), hcell, sin_sub_sin]
  exact sum_congr rfl fun _ _ ↦ by ring_nf

/-- The discrete Fourier identity used in the proof of Proposition 3.4: $`\hat f(n)` is the
integral of the step function with values $`f(m)\cos(2\pi(n\Delta)(m\Delta))`. For $`x` in the
interval of $`n` this is $`\hat f(n) = \int S_N f(y)\cos(2\pi[x][y])\,dy`, where $`[y]` is the
center of the interval containing $`y`. -/
lemma dft_eq_integral_stair (f : ℤ → ℝ) (n : ℤ) :
    dft q f n =
      ∫ y, stair q (fun m ↦ f m * Real.cos (2 * π * (n * mesh q) * (m * mesh q))) y := by
  rw [integral_stair_eq_mesh_mul_sum, dft]
  refine congrArg _ (sum_congr rfl fun m _ ↦ congrArg _ (congrArg _ ?_))
  rw [div_eq_mul_inv, ← mesh_sq]
  ring

/-- The step function with values `f(m) cos(a (mΔ))` is bounded by `|S_N f|`. -/
lemma abs_stair_mul_cos_le (f : ℤ → ℝ) (a y : ℝ) :
    |stair q (fun m ↦ f m * Real.cos (a * (m * mesh q))) y| ≤ |stair q f y| := by
  obtain ⟨m, hm, hym⟩ | hc := em (∃ m ∈ residues q, y ∈ cell q m)
  · rw [stair_eq_of_mem hm hym, stair_eq_of_mem hm hym, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · simp [stair_eq_zero fun m hm hym ↦ hc ⟨m, hm, hym⟩]

/-- The rounding error in the proof of Proposition 3.4: if `x` lies in the interval of `n`, and
`|x|, |y| ≤ B`, then replacing `[x][y]` by `xy` changes the integrand of `dft_eq_integral_stair` by
at most `2π(B + 1)Δ |S_N f(y)|`. -/
lemma abs_stair_mul_cos_sub_le (f : ℤ → ℝ) {n : ℤ} {x y B : ℝ} (hxn : x ∈ cell q n)
    (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |stair q (fun m ↦ f m * Real.cos (2 * π * (n * mesh q) * (m * mesh q))) y -
        stair q f y * Real.cos (2 * π * x * y)| ≤
      |stair q f y| * (2 * π * (B + 1) * mesh q) := by
  have hΔ := mesh_pos q
  have hΔ1 : mesh q ≤ 1 := inv_le_one_of_one_le₀ (by simp [Real.one_le_sqrt])
  obtain ⟨m, hm, hym⟩ | hc := em (∃ m ∈ residues q, y ∈ cell q m)
  · rw [stair_eq_of_mem hm hym, stair_eq_of_mem hm hym, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans ?_) (abs_nonneg _)
    obtain ⟨h1, h2⟩ := abs_sub_lt_iff.1 (mem_cell_iff.1 hxn)
    obtain ⟨h3, h4⟩ := abs_sub_lt_iff.1 (mem_cell_iff.1 hym)
    obtain ⟨h5, h6⟩ := abs_le.1 hx
    obtain ⟨h7, h8⟩ := abs_le.1 hy
    have key : |n * mesh q * (m * mesh q) - x * y| ≤ (B + 1) * mesh q := by
      rw [abs_le]
      constructor <;> nlinarith
    calc |2 * π * (n * mesh q) * (m * mesh q) - 2 * π * x * y|
        = 2 * π * |n * mesh q * (m * mesh q) - x * y| := by
          rw [show 2 * π * (n * mesh q) * (m * mesh q) - 2 * π * x * y =
            2 * π * (n * mesh q * (m * mesh q) - x * y) by ring, abs_mul,
            abs_of_pos Real.two_pi_pos]
      _ ≤ 2 * π * ((B + 1) * mesh q) := by gcongr
      _ = 2 * π * (B + 1) * mesh q := by ring
  · simp [stair_eq_zero fun m hm hym ↦ hc ⟨m, hm, hym⟩]

/-- The pointwise bound in the proof of Proposition 3.4: for a normalized eigenfunction and
`x ∈ I = [-B, B]`,
`|S_N f(x)| ≤ |∫_I S_N f(y) cos(2πxy) dy| + ∫_{Iᶜ} |S_N f| + 2π(B + 1)Δ`. It combines
`dft_eq_integral_stair`, `f̂ = sf` and the rounding error. -/
lemma EigenNormalized.abs_stair_le {s : ℝ} (hs : s = 1 ∨ s = -1) {f : ℤ → ℝ}
    (hf : EigenNormalized s q f) {B x : ℝ} (hx : x ∈ Set.Icc (-B) B) :
    |stair q f x| ≤ |∫ y in Set.Icc (-B) B, stair q f y * Real.cos (2 * π * x * y)| +
      (∫ y in (Set.Icc (-B) B)ᶜ, |stair q f y|) + 2 * π * (B + 1) * mesh q := by
  set I : Set ℝ := Set.Icc (-B) B
  have hI : MeasurableSet I := measurableSet_Icc
  have hext : 0 ≤ ∫ y in Iᶜ, |stair q f y| := setIntegral_nonneg hI.compl fun _ _ ↦ abs_nonneg _
  have hB : 0 ≤ B := by linarith [hx.1, hx.2]
  obtain ⟨n, hn, hxn⟩ | hc := em (∃ n ∈ residues q, x ∈ cell q n)
  swap
  · rw [stair_eq_zero fun n hn hxn ↦ hc ⟨n, hn, hxn⟩, abs_zero]
    have := mesh_pos q
    positivity
  set g : ℤ → ℝ := fun m ↦ f m * Real.cos (2 * π * (n * mesh q) * (m * mesh q))
  have hgi : Integrable (stair q g) := integrable_stair _ _
  have hfi : Integrable (stair q f) := integrable_stair _ _
  have hci : Integrable fun y ↦ stair q f y * Real.cos (2 * π * x * y) :=
    hfi.mul_bdd (c := 1) (by fun_prop) (.of_forall fun y ↦ Real.abs_cos_le_one _)
  -- `|S_N f(x)| = |s f(n)| = |f̂(n)| = |∫ S_N g|`
  have hid : |stair q f x| = |∫ y, stair q g y| := by
    rw [stair_eq_of_mem hn hxn, ← dft_eq_integral_stair, hf.eigen n hn, abs_mul,
      (abs_eq zero_le_one).2 hs, one_mul]
  -- the exterior part and the rounding error on `I`
  have hout : |∫ y in Iᶜ, stair q g y| ≤ ∫ y in Iᶜ, |stair q f y| :=
    abs_integral_le_integral_abs.trans (setIntegral_mono hgi.abs.integrableOn hfi.abs.integrableOn
      fun y ↦ by simpa [g, mul_assoc] using abs_stair_mul_cos_le f (2 * π * (n * mesh q)) y)
  have hin : |(∫ y in I, stair q g y) - ∫ y in I, stair q f y * Real.cos (2 * π * x * y)| ≤
      2 * π * (B + 1) * mesh q := by
    rw [← integral_sub hgi.integrableOn hci.integrableOn]
    refine abs_integral_le_integral_abs.trans <| (setIntegral_mono_on
      (hgi.integrableOn.sub hci.integrableOn).abs (hfi.abs.integrableOn.mul_const _) hI
      fun y hy ↦ abs_stair_mul_cos_sub_le f hxn (abs_le.2 hx) (abs_le.2 hy)).trans ?_
    rw [integral_mul_const]
    refine mul_le_of_le_one_left (by have := mesh_pos q; positivity) ?_
    exact (setIntegral_le_integral hfi.abs (.of_forall fun _ ↦ abs_nonneg _)).trans_eq
      ((integral_abs_stair f).trans hf.norm)
  rw [hid, ← integral_add_compl hI hgi]
  have h1 := abs_add_le ((∫ y in I, stair q g y) - ∫ y in I, stair q f y * Real.cos (2 * π * x * y))
    (∫ y in I, stair q f y * Real.cos (2 * π * x * y))
  have h2 := abs_add_le (∫ y in I, stair q g y) (∫ y in Iᶜ, stair q g y)
  simp only [sub_add_cancel] at h1
  linarith

end SignUncertainty
