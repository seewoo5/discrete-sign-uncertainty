import Mathlib

/-!
# Comparator challenge: the positive summation formula

The theorem below records the statement that `SignUncertainty.exists_summation_formula`
(`SignUncertainty/Discrete/UniformMinus/Main.lean`) is required to prove. Let
`q ≥ 3`, `N = 2q + 1` and `k_q = ⌈√N⌉ - 1`. There are real numbers `a(k_q), …, a(q) ≥ 0` with
`a(q) > 0` such that

`f(0) + 2 ∑_{m=k_q}^{q} a(m) f(m) = f̂(0) + 2 ∑_{m=k_q}^{q} a(m) f̂(m)`

for every even `f : ℤ/Nℤ → ℝ`, where `f̂` is the unitary DFT. This is Theorem 1.3 (label
`thm:summation-neg-one-general`) of the paper
*Discrete sign uncertainty constants and their limits*. Equation numbers below refer to the
manuscript.

The definitions are copied from `SignUncertainty/Defs.lean`, and Comparator
checks that the solution uses identical ones, so the statement can be read in this file alone.
See `README.md` for what the check guarantees and how to run it.

* `udft q f` is the unitary DFT (1.4), `f̂(n) = N^{-1/2} ∑_{m ∈ ℤ/N} f(m) e^{-2πimn/N}`, that is
  `N^{-1/2}` times Mathlib's `ZMod.dft`. For a real even `f` it is real, and the statement uses
  its real part.
* The coefficients are indexed by natural numbers `m`. Only `a(m)` with `k_q ≤ m ≤ q` enter.
-/

open Real

namespace SignUncertainty

/-- The unitary DFT (1.4) of a real function on `ℤ/N`, `N = 2q + 1`:
`f̂(n) = N^{-1/2} ∑_{m ∈ ℤ/N} f(m) e^{-2πimn/N}`. Mathlib's `ZMod.dft` is the same sum without the
factor `N^{-1/2}`, on complex functions. -/
noncomputable def udft (q : ℕ) (f : ZMod (2 * q + 1) → ℝ) : ZMod (2 * q + 1) → ℂ :=
  (√(2 * q + 1) : ℂ)⁻¹ • ZMod.dft fun m ↦ (f m : ℂ)

/-- **The summation formula**: for `q ≥ 3` and `k = ⌈√(2q+1)⌉ - 1` there are `a(k), …, a(q) ≥ 0`
with `a(q) > 0` and `f(0) + 2 ∑_{m=k}^{q} a(m) f(m) = f̂(0) + 2 ∑_{m=k}^{q} a(m) f̂(m)` for every
even `f : ℤ/(2q+1) → ℝ`. -/
theorem exists_summation_formula {q : ℕ} (hq : 3 ≤ q) :
    ∃ a : ℕ → ℝ, (∀ m ∈ Finset.Icc (⌈√(2 * q + 1)⌉₊ - 1) q, 0 ≤ a m) ∧ 0 < a q ∧
      ∀ f : ZMod (2 * q + 1) → ℝ, (∀ n, f (-n) = f n) →
        f 0 + 2 * ∑ m ∈ Finset.Icc (⌈√(2 * q + 1)⌉₊ - 1) q, a m * f m =
          (udft q f 0).re + 2 * ∑ m ∈ Finset.Icc (⌈√(2 * q + 1)⌉₊ - 1) q,
            a m * (udft q f m).re :=
  sorry

end SignUncertainty
