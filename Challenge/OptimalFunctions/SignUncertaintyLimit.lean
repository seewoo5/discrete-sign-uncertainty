import Mathlib

/-!
# Comparator challenge: the limit of Conjecture 3.4

The theorem below records the statement that `Research.SignUncertainty.conjecture_3_4`
(`OptimalFunctions/SignUncertainty/Main.lean`) is required to prove: for `s = ±1`,

`lim_{q → ∞} A_s^disc(q) / √(2q+1) = A_s(1)`.

This is the limiting assertion of Conjecture 3.4 of Gonçalves, Oliveira e Silva and Ramos,
*New sign uncertainty principles*, Discrete Analysis 2023 (arXiv:2003.10771v4, §3.1), and
Theorem `thm:limit` of the paper
*Discrete sign uncertainty constants*.

The definitions are copied from `OptimalFunctions/SignUncertainty/Defs.lean`, and Comparator
checks that the solution uses identical ones, so the statement can be read in this file alone.
See `README.md` for what the check guarantees and how to run it.

The sign `s` is a real number, and the theorem assumes `s = 1 ∨ s = -1`.

* `signConst s` is `A_s(1)`, the infimum of `√(r(f) r(s f̂))` over the class `𝒜_s(1)` of the
  paper, (1.2)–(1.3). The Fourier transform has the normalization (1.1),
  `f̂(ξ) = ∫ f(x) e^{-2πixξ} dx`.
* `discConst s q` is `A_s^disc(q)` of Problem 3.1: the least `k` for which some `v ∈ 𝒜_s^disc(q)`
  has `v(n) ≥ 0` and `s v̂(n) ≥ 0` for `k ≤ |n| ≤ q` (Definition 3.2), where `v̂` is the unitary
  DFT on `ℤ/(2q+1)`. Vectors are functions `ℤ → ℝ`, of which only the values at the centered
  residues `-q, …, q` enter.
* Both constants are infima (`sInf`), which are `0` for an empty set. For `s = ±1` the class
  `𝒜_s(1)` is nonempty, and for large `q` some `k` is feasible, so for large `q` both are the
  true infima and `discConst s q` is the least feasible `k`.
-/

open MeasureTheory Real
open scoped FourierTransform

namespace Research.SignUncertainty

/-! ### The continuous problem -/

/-- The radius of the last sign change, `r(g) = inf {r > 0 : g(x) ≥ 0 whenever |x| ≥ r}`. -/
noncomputable def signRadius (g : ℝ → ℝ) : ℝ :=
  sInf {r | 0 < r ∧ ∀ x, r ≤ |x| → 0 ≤ g x}

/-- `g` is eventually nonnegative: `g(x) ≥ 0` for all sufficiently large `|x|`. -/
def EventuallyNonneg (g : ℝ → ℝ) : Prop :=
  ∃ r, ∀ x, r ≤ |x| → 0 ≤ g x

/-- The Fourier transform `ξ ↦ ∫ f(x) e^{-2πixξ} dx` of a real function, as a complex
function (normalization (1.1) of the paper). -/
noncomputable def fourierC (f : ℝ → ℝ) : ℝ → ℂ :=
  𝓕 (fun x => (f x : ℂ))

/-- The real part of the Fourier transform. For an even real integrable `f` this is the whole
Fourier transform. -/
noncomputable def fourierRe (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (fourierC f ξ).re

/-- The class `𝒜_s(1)` of the paper, (1.2)–(1.3): nonzero real even functions `f` with
`f, f̂ ∈ L¹`, `f` and `s f̂` eventually nonnegative, `f̂(0) ≤ 0` and `s f(0) ≤ 0`.
Pointwise values refer to the continuous representative, so `f` is required to be continuous
(for `f, f̂ ∈ L¹` Fourier inversion provides it). -/
structure Admissible (s : ℝ) (f : ℝ → ℝ) : Prop where
  /-- `f` is not identically zero. -/
  ne_zero : ∃ x, f x ≠ 0
  /-- `f` is the continuous representative of its `L¹` class. -/
  continuous : Continuous f
  /-- `f` is even; equivalently `f̂` is real-valued. -/
  even : ∀ x, f (-x) = f x
  /-- `f ∈ L¹`. -/
  integrable : Integrable f
  /-- `f̂ ∈ L¹`. -/
  integrable_fourier : Integrable (fourierC f)
  /-- `f` is eventually nonnegative. -/
  eventuallyNonneg : EventuallyNonneg f
  /-- `s f̂` is eventually nonnegative. -/
  eventuallyNonneg_fourier : EventuallyNonneg fun ξ => s * fourierRe f ξ
  /-- `f̂(0) ≤ 0`. -/
  fourier_zero_nonpos : fourierRe f 0 ≤ 0
  /-- `s f(0) ≤ 0`. -/
  origin : s * f 0 ≤ 0

/-- The sign uncertainty constant `A_s(1) = inf_{f ∈ 𝒜_s(1)} √(r(f) r(s f̂))`. -/
noncomputable def signConst (s : ℝ) : ℝ :=
  sInf ((fun f => √(signRadius f * signRadius fun ξ => s * fourierRe f ξ)) '' {f | Admissible s f})

/-! ### The discrete problem -/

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

open Filter Topology in
/-- **Conjecture 3.4, limiting assertion**: for `s = ±1`, `A_s^disc(q)/√(2q+1) → A_s(1)`. -/
theorem conjecture_3_4 {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun q : ℕ => (discConst s q : ℝ) / √(2 * q + 1)) atTop (𝓝 (signConst s)) :=
  sorry

end Research.SignUncertainty
