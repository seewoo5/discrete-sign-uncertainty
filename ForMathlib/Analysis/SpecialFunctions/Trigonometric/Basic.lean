module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cosines at the vertices of a regular polygon

Elementary inequalities for `sin` and `cos` at integer multiples of `π / M`, the angles of the
vertices of a regular `M`-gon (or `2M`-gon).

* Two consecutive multiples of `π / M` never straddle a zero of `sin`, so
  `sin (π u / M) * sin (π (u + 1) / M) ≥ 0`.
* Hence no vertex cosine `cos (2π s / M)` lies strictly between the cosines of two adjacent
  vertices `a` and `a + 1`.
* If `M ∣ 2a + 1`, then `cos (2π a / M) = -cos (π / M)` is the least vertex cosine.
* An odd multiple `u` of `π / M` has `cos (π u / M) < cos (π / M)` unless `u ≡ ±1 (mod 2M)`.

Upstream target: `Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean`.

## Main results

* `Real.sin_mul_sin_add_one_nonneg`
* `Real.cos_sub_cos_mul_cos_sub_cos_add_one_nonneg`
* `Real.cos_le_cos_of_dvd_two_mul_add_one`
* `Real.cos_pi_mul_div_lt_cos_pi_div`
-/

public section

open scoped Real

namespace Real

/-- Consecutive multiples of `π / M` do not straddle a zero of `sin`. -/
theorem sin_mul_sin_add_one_nonneg (M : ℕ) (u : ℤ) :
    0 ≤ sin (π * u / M) * sin (π * (u + 1) / M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  obtain ⟨k, r, hr0, hrM, rfl⟩ : ∃ k r : ℤ, 0 ≤ r ∧ r < M ∧ u = M * k + r :=
    ⟨u / M, u % M, Int.emod_nonneg u (by lia), Int.emod_lt_of_pos u (by lia),
      (Int.mul_ediv_add_emod u M).symm⟩
  have h (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ M) : 0 ≤ sin (π * x / M) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ (by positivity)]; gcongr)
  have e (x : ℝ) : π * (M * k + x) / M = π * x / M + k * π := by field_simp; ring
  push_cast
  rw [e, add_assoc, e, sin_add_int_mul_pi, sin_add_int_mul_pi, mul_mul_mul_comm]
  exact mul_nonneg (mul_self_nonneg _) (mul_nonneg (h r (mod_cast hr0) (mod_cast hrM.le))
    (h (r + 1) (by positivity) (mod_cast hrM)))

/-- No vertex cosine of the regular `M`-gon lies strictly between the cosines of two adjacent
vertices: `(cos (2πs/M) - cos (2πa/M)) (cos (2πs/M) - cos (2π(a+1)/M)) ≥ 0`. -/
theorem cos_sub_cos_mul_cos_sub_cos_add_one_nonneg (M : ℕ) (s a : ℤ) :
    0 ≤ (cos (2 * π * s / M) - cos (2 * π * a / M)) *
      (cos (2 * π * s / M) - cos (2 * π * (a + 1) / M)) := by
  rw [cos_sub_cos, cos_sub_cos]
  convert mul_nonneg (mul_nonneg zero_le_four (sin_mul_sin_add_one_nonneg M (s + a)))
    (sin_mul_sin_add_one_nonneg M (s - a - 1)) using 1
  push_cast
  ring_nf

/-- If `M ∣ 2a + 1`, the vertex `a` of the regular `M`-gon has the least cosine. -/
theorem cos_le_cos_of_dvd_two_mul_add_one {M : ℕ} {a : ℤ} (ha : (M : ℤ) ∣ 2 * a + 1) (s : ℤ) :
    cos (2 * π * a / M) ≤ cos (2 * π * s / M) := by
  obtain ⟨t, ht⟩ := ha
  obtain ⟨hM, w, rfl⟩ := Int.odd_mul.1 (ht ▸ odd_two_mul_add_one a)
  have hM0 := ((Int.odd_natCast M).1 hM).pos
  have ht' : (2 * a + 1 : ℝ) = M * (2 * w + 1) := by exact_mod_cast ht
  have e : (2 * π * s / M - 2 * π * a / M) / 2 = π * (s + a + 1) / M - w * (2 * π) - π := by
    field_simp
    linear_combination -ht'
  rw [← sub_nonneg, cos_sub_cos, e, sin_sub_pi, sin_sub_int_mul_two_pi]
  convert mul_nonneg zero_le_two (sin_mul_sin_add_one_nonneg M (s + a)) using 1
  push_cast
  ring_nf

/-- An odd multiple `u` of `π / M` with `u ≢ ±1 (mod 2M)` has cosine strictly less than
`cos (π / M)`. -/
theorem cos_pi_mul_div_lt_cos_pi_div {M : ℕ} (hM : 0 < M) {u : ℤ} (hu : Odd u)
    (h₁ : ¬ (2 * M : ℤ) ∣ u - 1) (h₂ : ¬ (2 * M : ℤ) ∣ u + 1) :
    cos (π * u / M) < cos (π / M) := by
  obtain ⟨m, rfl⟩ := hu
  have hs (n : ℤ) (h : ¬ (2 * M : ℤ) ∣ 2 * n) : sin (π * n / M) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h0
    field_simp at hk
    exact h ⟨k, by rw [← @Int.cast_inj ℝ]; push_cast; linarith⟩
  have h := (sin_mul_sin_add_one_nonneg M m).lt_of_ne' <| mul_ne_zero (hs m (by simpa using h₁))
    (by exact_mod_cast hs (m + 1) (by convert h₂ using 2; ring))
  rw [← sub_neg, cos_sub_cos]
  convert neg_neg_of_pos (mul_pos two_pos h) using 1
  push_cast
  ring_nf

end Real
