module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.SuccPred.Int

/-!
# Sums of periodic functions over a period

A sum of an `N`-periodic function on `ℤ` over any `N` consecutive integers equals its sum over
`0, …, N - 1`.

Upstream target: `Mathlib/Algebra/BigOperators/Intervals.lean`.

## Main results

* `Function.Periodic.sum_Ico_int`: `∑ n ∈ Ico a (a + N), f n = ∑ k ∈ range N, f k` for an
  `N`-periodic `f : ℤ → M`.
-/

public section

open Finset

namespace Function.Periodic

variable {M : Type*} [AddCommMonoid M]

/-- The sum of an `N`-periodic function over `N` consecutive integers does not depend on the
starting point. -/
theorem sum_Ico_int {f : ℤ → M} {N : ℕ} (hf : Periodic f N) (a : ℤ) :
    ∑ n ∈ Ico a (a + N), f n = ∑ k ∈ range N, f k := by
  have h : Periodic (fun b : ℤ ↦ ∑ n ∈ Ico b (b + N), f n) 1 := fun b ↦ by
    dsimp only
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    rw [add_right_comm, ← insert_Ico_right_eq_Ico_add_one (by lia),
      ← insert_Ico_add_one_left_eq_Ico (by lia : b < b + N), sum_insert (by simp),
      sum_insert (by simp), hf b]
  simpa [Int.Ico_eq_finset_map] using h.int_mul_eq a

end Function.Periodic
