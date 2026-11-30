module

public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Geometric sums of complex roots of unity

The orthogonality relation `∑_{k=0}^{M-1} e^{2πipk/M} = M · [M ∣ p]` for integer `p`.

Upstream target: `Mathlib/RingTheory/RootsOfUnity/Complex.lean`.

## Main results

* `Complex.sum_range_exp_two_pi_mul_I`: the sum is `M` if `M ∣ p` and `0` otherwise.
-/

public section

open Finset

namespace Complex

/-- Orthogonality of the characters of `ℤ/Mℤ`: `∑_{k<M} e^{2πipk/M}` is `M` if `M ∣ p` and `0`
otherwise. -/
theorem sum_range_exp_two_pi_mul_I (M : ℕ) (p : ℤ) :
    ∑ k ∈ range M, exp (2 * Real.pi * I * p * k / M) = if (M : ℤ) ∣ p then (M : ℂ) else 0 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hω := isPrimitiveRoot_exp M hM
  have hterm (k : ℕ) :
      exp (2 * Real.pi * I * p * k / M) = (exp (2 * Real.pi * I / M) ^ p) ^ k := by
    rw [← exp_int_mul, ← exp_nat_mul]
    ring_nf
  simp_rw [hterm, ← hω.zpow_eq_one_iff_dvd]
  split_ifs with hp
  · simp [hp]
  · rw [geom_sum_eq hp, ← zpow_natCast, ← zpow_mul,
      (hω.zpow_eq_one_iff_dvd _).2 (dvd_mul_left _ _), sub_self, zero_div]

end Complex
