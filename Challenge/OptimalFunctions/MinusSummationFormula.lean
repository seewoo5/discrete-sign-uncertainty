import Mathlib

/-!
# Comparator challenge: the positive summation formula

The theorem below records the statement that `Research.SignUncertainty.exists_summation_formula`
(`OptimalFunctions/SignUncertainty/Discrete/UniformMinus/Main.lean`) is required to prove. Let
`q ≥ 3`, `N = 2q + 1` and `k_q = ⌈√N⌉ - 1`. There are real numbers `a(k_q), …, a(q) ≥ 0` with
`a(q) > 0` such that

`f(0) + 2 ∑_{m=k_q}^{q} a(m) f(m) = f̂(0) + 2 ∑_{m=k_q}^{q} a(m) f̂(m)`

for every even `f : ℤ/Nℤ → ℝ`, where `f̂` is the unitary DFT. This is Theorem
`thm:summation-neg-one-general` of the paper
*Discrete sign uncertainty constants*.

The definitions are copied from `OptimalFunctions/SignUncertainty/Defs.lean`, and Comparator
checks that the solution uses identical ones, so the statement can be read in this file alone.
See `README.md` for what the check guarantees and how to run it.

* A function on `ℤ/Nℤ` is a function `f : ℤ → ℝ`, of which only the values at the centered
  residues `-q, …, q` enter. It is even if `f(-n) = f(n)` for every `n`.
* `dft q f` is `f̂(k) = N^{-1/2} ∑_{n=-q}^{q} f(n) e^{-2πink/N}`, written in its cosine form,
  which agrees with it for even `f`.
* The coefficients are indexed by natural numbers `m`. Only `a(m)` with `k_q ≤ m ≤ q` enter.
-/

open Real

namespace Research.SignUncertainty

/-- The centered residues `{-q, …, q}` representing `ℤ/(2q+1)`. -/
def residues (q : ℕ) : Finset ℤ :=
  Finset.Icc (-(q : ℤ)) q

/-- The mesh `Δ = (2q+1)^{-1/2}`. -/
noncomputable def mesh (q : ℕ) : ℝ :=
  (√(2 * q + 1))⁻¹

/-- The unitary DFT of an even vector on `ℤ/(2q+1)`,
`v̂(k) = (2q+1)^{-1/2} ∑_{n=-q}^{q} v(n) cos(2π n k/(2q+1))`.
For even `v` this equals `(2q+1)^{-1/2} ∑ v(n) e^{-2πi kn/(2q+1)}`. Only the values `v(n)`,
`|n| ≤ q`, enter. -/
noncomputable def dft (q : ℕ) (v : ℤ → ℝ) (k : ℤ) : ℝ :=
  mesh q * ∑ n ∈ residues q, v n * Real.cos (2 * π * n * k / (2 * q + 1))

/-- **The summation formula**: for `q ≥ 3` and `k = ⌈√(2q+1)⌉ - 1` there are `a(k), …, a(q) ≥ 0`
with `a(q) > 0` and `f(0) + 2 ∑_{m=k}^{q} a(m) f(m) = f̂(0) + 2 ∑_{m=k}^{q} a(m) f̂(m)` for every
even `f`. -/
theorem exists_summation_formula {q : ℕ} (hq : 3 ≤ q) :
    ∃ a : ℕ → ℝ, (∀ m ∈ Finset.Icc (⌈√(2 * q + 1 : ℝ)⌉₊ - 1) q, 0 ≤ a m) ∧ 0 < a q ∧
      ∀ f : ℤ → ℝ, (∀ n, f (-n) = f n) →
        f 0 + 2 * ∑ m ∈ Finset.Icc (⌈√(2 * q + 1 : ℝ)⌉₊ - 1) q, a m * f m =
          dft q f 0 + 2 * ∑ m ∈ Finset.Icc (⌈√(2 * q + 1 : ℝ)⌉₊ - 1) q, a m * dft q f m :=
  sorry

end Research.SignUncertainty
