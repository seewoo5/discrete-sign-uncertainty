module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# The derivative of a Hermite polynomial and the three-term recurrence

The probabilists' Hermite polynomials are defined by
`hermite (n + 1) = X * hermite n - derivative (hermite n)`. They form an Appell sequence,
`derivative (hermite (n + 1)) = (n + 1) * hermite n`, and hence satisfy the three-term recurrence
`hermite (n + 2) = X * hermite (n + 1) - (n + 1) * hermite n`.

Upstream target: `Mathlib/RingTheory/Polynomial/Hermite/Basic.lean`, after `hermite_one`.

## Main results

* `Polynomial.derivative_hermite_add_one`: `derivative (hermite (n + 1)) = (n + 1) * hermite n`.
* `Polynomial.derivative_hermite`: `derivative (hermite n) = n * hermite (n - 1)`.
* `Polynomial.hermite_add_two`: the three-term recurrence
  `hermite (n + 2) = X * hermite (n + 1) - (n + 1) * hermite n`.
-/

public section

namespace Polynomial

/-- The Hermite polynomials form an Appell sequence:
`derivative (hermite (n + 1)) = (n + 1) * hermite n`. -/
theorem derivative_hermite_add_one (n : ℕ) :
    derivative (hermite (n + 1)) = (n + 1) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, derivative_add, derivative_natCast, derivative_one, add_zero, zero_mul,
      zero_add, hermite_succ n]
    push_cast
    ring

/-- The derivative of a Hermite polynomial: `derivative (hermite n) = n * hermite (n - 1)`. -/
theorem derivative_hermite (n : ℕ) : derivative (hermite n) = n * hermite (n - 1) := by
  cases n with
  | zero => simp
  | succ n => rw [derivative_hermite_add_one, Nat.add_sub_cancel, Nat.cast_succ]

/-- The three-term recurrence `hermite (n + 2) = X * hermite (n + 1) - (n + 1) * hermite n`. -/
theorem hermite_add_two (n : ℕ) :
    hermite (n + 2) = X * hermite (n + 1) - (n + 1 : ℤ[X]) * hermite n := by
  rw [hermite_succ (n + 1), derivative_hermite_add_one]

end Polynomial
