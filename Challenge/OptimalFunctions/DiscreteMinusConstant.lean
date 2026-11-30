import Mathlib

/-!
# Comparator challenge: `A₋^disc(q) = ⌈√(2q+1)⌉`

The theorem below records the statement that `Research.SignUncertainty.discConst_neg_eq_ceil`
(`OptimalFunctions/SignUncertainty/Discrete/UniformMinus/Main.lean`) is required to prove:

`A₋^disc(q) = ⌈√(2q+1)⌉` for every `q ≥ 3`.

This is Theorem `thm:negdiscexact` of the paper
*Discrete sign uncertainty constants*. For `2q + 1 = ℓ²` it is Conjecture 3.7 of
Gonçalves, Oliveira e Silva and Ramos, *New sign uncertainty principles*, Discrete Analysis 2023
(arXiv:2003.10771v4, §3.1).

The definitions are copied from `OptimalFunctions/SignUncertainty/Defs.lean`, and Comparator
checks that the solution uses identical ones, so the statement can be read in this file alone.
See `README.md` for what the check guarantees and how to run it.

`discConst s q` is `A_s^disc(q)` of Problem 3.1 of the paper, with `s = -1`: the least `k` for
which some `v ∈ 𝒜_s^disc(q)` has `v(n) ≥ 0` and `s v̂(n) ≥ 0` for `k ≤ |n| ≤ q` (Definition 3.2),
where `v̂` is the unitary DFT on `ℤ/(2q+1)`. Vectors are functions `ℤ → ℝ`, of which only the
values at the centered residues `-q, …, q` enter. As an infimum of natural numbers, `discConst`
would be `0` if no `k` were feasible; for `q ≥ 3` the value `k = ⌈√(2q+1)⌉` is feasible, so the
theorem is about the true minimum.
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

/-- The set `𝒜_s^disc(q)` of Problem 3.1: even vectors with `s v(0) ≤ 0`, `v̂(0) ≤ 0`,
`v(±q) ≥ 1` and `s v̂(±q) ≥ 1`. (Evenness of `v` and of `v̂` gives the `-q` conditions.) -/
structure DiscAdmissible (s : ℝ) (q : ℕ) (v : ℤ → ℝ) : Prop where
  /-- `v` is even. -/
  even : ∀ n, v (-n) = v n
  /-- `s v(0) ≤ 0`. -/
  origin : s * v 0 ≤ 0
  /-- `v̂(0) ≤ 0`. -/
  dft_origin : dft q v 0 ≤ 0
  /-- `v(q) ≥ 1`. -/
  endpoint : 1 ≤ v q
  /-- `s v̂(q) ≥ 1`. -/
  dft_endpoint : 1 ≤ s * dft q v q

/-- The tail condition with cutoff `k`: `v(n) ≥ 0` and `s v̂(n) ≥ 0` for `k ≤ |n| ≤ q`. -/
def TailNonneg (s : ℝ) (q k : ℕ) (v : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, k ≤ |n| → |n| ≤ q → 0 ≤ v n ∧ 0 ≤ s * dft q v n

/-- `s`-feasibility of `(k, q)` (Definition 3.2): some `v ∈ 𝒜_s^disc(q)` has cutoff `k_{sv} ≤ k`. -/
def Feasible (s : ℝ) (q k : ℕ) : Prop :=
  ∃ v : ℤ → ℝ, DiscAdmissible s q v ∧ TailNonneg s q k v

/-- `A_s^disc(q)`, the least `k` for which `(k, q)` is `s`-feasible (Problem 3.1). -/
noncomputable def discConst (s : ℝ) (q : ℕ) : ℕ :=
  sInf {k | Feasible s q k}

/-- **`A₋^disc(q) = ⌈√(2q+1)⌉` for every `q ≥ 3`.** -/
theorem discConst_neg_eq_ceil {q : ℕ} (hq : 3 ≤ q) : discConst (-1) q = ⌈√(2 * q + 1 : ℝ)⌉₊ :=
  sorry

end Research.SignUncertainty
