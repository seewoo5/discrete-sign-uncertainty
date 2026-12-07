import Mathlib

/-!
# Comparator challenge: `A₋^disc(q) = ⌈√(2q+1)⌉`

The theorem below records the statement that `SignUncertainty.discConst_neg_eq_ceil`
(`SignUncertainty/Discrete/UniformMinus/Main.lean`) is required to prove:

`A₋^disc(q) = ⌈√(2q+1)⌉` for every `q ≥ 3`.

This is Theorem 1.2 (label `thm:negdiscexact`) of the paper
*Discrete sign uncertainty constants and their limits*. For `2q + 1 = ℓ²` it was conjectured by
Gonçalves, Oliveira e Silva and Ramos, *New sign uncertainty principles*, Discrete Analysis 2023
(arXiv:2003.10771v4), as their Conjecture 3.7. Equation numbers below refer to the manuscript.

The definitions are copied from `SignUncertainty/Defs.lean`, and Comparator
checks that the solution uses identical ones, so the statement can be read in this file alone.
See `README.md` for what the check guarantees and how to run it.

`discConst s q` is `A_s^disc(q)` of (1.7), with `s = -1`: the least `k` for which some
`f ∈ 𝒜_s^disc(q)` has `f(n) ≥ 0` and `s f̂(n) ≥ 0` for `k ≤ |n| ≤ q`. Here `f` is a real function
on `ℤ/(2q+1)` and `f̂` its unitary DFT (1.4), `(2q+1)^{-1/2}` times Mathlib's `ZMod.dft`. As an
infimum of natural numbers, `discConst` would be `0` if no `k` were feasible; for `q ≥ 3` the
value `k = ⌈√(2q+1)⌉` is feasible, so the theorem is about the true minimum.
-/

open Real

namespace SignUncertainty

/-- The unitary DFT (1.4) of a real function on `ℤ/N`, `N = 2q + 1`:
`f̂(n) = N^{-1/2} ∑_{m ∈ ℤ/N} f(m) e^{-2πimn/N}`. Mathlib's `ZMod.dft` is the same sum without the
factor `N^{-1/2}`, on complex functions. -/
noncomputable def udft (q : ℕ) (f : ZMod (2 * q + 1) → ℝ) : ZMod (2 * q + 1) → ℂ :=
  (√(2 * q + 1) : ℂ)⁻¹ • ZMod.dft fun m ↦ (f m : ℂ)

/-- The set `𝒜_s^disc(q)` of (1.5): real even functions on `ℤ/(2q+1)` with `s f(0) ≤ 0`,
`f̂(0) ≤ 0`, `f(±q) ≥ 1` and `s f̂(±q) ≥ 1`. The transform of a real even function is real, so the
conditions are on its real part; by evenness, those at `±q` are stated at `q`. -/
structure DiscAdmissible (s : ℝ) (q : ℕ) (f : ZMod (2 * q + 1) → ℝ) : Prop where
  /-- `f` is even. -/
  even : ∀ n, f (-n) = f n
  /-- `s f(0) ≤ 0`. -/
  origin : s * f 0 ≤ 0
  /-- `f̂(0) ≤ 0`. -/
  dft_origin : (udft q f 0).re ≤ 0
  /-- `f(q) ≥ 1`. -/
  endpoint : 1 ≤ f q
  /-- `s f̂(q) ≥ 1`. -/
  dft_endpoint : 1 ≤ s * (udft q f q).re

/-- The tail condition with cutoff `k`: `f(n) ≥ 0` and `s f̂(n) ≥ 0` for the representatives
`n` with `k ≤ |n| ≤ q`. -/
def TailNonneg (s : ℝ) (q k : ℕ) (f : ZMod (2 * q + 1) → ℝ) : Prop :=
  ∀ n : ℤ, k ≤ |n| → |n| ≤ q → 0 ≤ f n ∧ 0 ≤ s * (udft q f n).re

/-- The condition `k_s(f) ≤ k` of (1.6) for some `f ∈ 𝒜_s^disc(q)`. -/
def Feasible (s : ℝ) (q k : ℕ) : Prop :=
  ∃ f : ZMod (2 * q + 1) → ℝ, DiscAdmissible s q f ∧ TailNonneg s q k f

/-- `A_s^disc(q)` of (1.7): the least `k` with `k_s(f) ≤ k` for some `f ∈ 𝒜_s^disc(q)`. -/
noncomputable def discConst (s : ℝ) (q : ℕ) : ℕ :=
  sInf {k | Feasible s q k}

/-- **`A₋^disc(q) = ⌈√(2q+1)⌉` for every `q ≥ 3`.** -/
theorem discConst_neg_eq_ceil {q : ℕ} (hq : 3 ≤ q) : discConst (-1) q = ⌈√(2 * q + 1)⌉₊ :=
  sorry

end SignUncertainty
