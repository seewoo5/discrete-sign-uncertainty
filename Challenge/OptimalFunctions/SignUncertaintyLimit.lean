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
* `discConst s q` is `A_s^disc(q)` of (1.7): the least `k` for which some `f ∈ 𝒜_s^disc(q)`
  has `f(n) ≥ 0` and `s f̂(n) ≥ 0` for `k ≤ |n| ≤ q`. Here `f` is a real function on
  `ℤ/(2q+1)` and `f̂` its unitary DFT (1.4), `(2q+1)^{-1/2}` times Mathlib's `ZMod.dft`.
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
  ne_zero : f ≠ 0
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

/-- The unitary DFT (1.4) on `ℤ/N`, `N = 2q + 1`: `f̂(n) = N^{-1/2} ∑_{m ∈ ℤ/N} f(m) e^{-2πimn/N}`.
Mathlib's `ZMod.dft` is the same sum without the factor `N^{-1/2}`. -/
noncomputable def udft (q : ℕ) (f : ZMod (2 * q + 1) → ℂ) : ZMod (2 * q + 1) → ℂ :=
  ((√(2 * q + 1) : ℝ) : ℂ)⁻¹ • ZMod.dft f

/-- The set `𝒜_s^disc(q)` of (1.5): real even functions on `ℤ/(2q+1)` with `s f(0) ≤ 0`,
`f̂(0) ≤ 0`, `f(±q) ≥ 1` and `s f̂(±q) ≥ 1`. The transform of a real even function is real, so the
conditions are on its real part; by evenness, those at `±q` are stated at `q`. -/
structure DiscAdmissible (s : ℝ) (q : ℕ) (f : ZMod (2 * q + 1) → ℝ) : Prop where
  /-- `f` is even. -/
  even : ∀ n, f (-n) = f n
  /-- `s f(0) ≤ 0`. -/
  origin : s * f 0 ≤ 0
  /-- `f̂(0) ≤ 0`. -/
  dft_origin : (udft q (fun m => (f m : ℂ)) 0).re ≤ 0
  /-- `f(q) ≥ 1`. -/
  endpoint : 1 ≤ f q
  /-- `s f̂(q) ≥ 1`. -/
  dft_endpoint : 1 ≤ s * (udft q (fun m => (f m : ℂ)) q).re

/-- The tail condition with cutoff `k`: `f(n) ≥ 0` and `s f̂(n) ≥ 0` for the representatives
`n` with `k ≤ |n| ≤ q`. -/
def TailNonneg (s : ℝ) (q k : ℕ) (f : ZMod (2 * q + 1) → ℝ) : Prop :=
  ∀ n : ℤ, k ≤ |n| → |n| ≤ q → 0 ≤ f n ∧ 0 ≤ s * (udft q (fun m => (f m : ℂ)) n).re

/-- The condition `k_s(f) ≤ k` of (1.6) for some `f ∈ 𝒜_s^disc(q)`. -/
def Feasible (s : ℝ) (q k : ℕ) : Prop :=
  ∃ f : ZMod (2 * q + 1) → ℝ, DiscAdmissible s q f ∧ TailNonneg s q k f

/-- `A_s^disc(q)` of (1.7): the least `k` with `k_s(f) ≤ k` for some `f ∈ 𝒜_s^disc(q)`. -/
noncomputable def discConst (s : ℝ) (q : ℕ) : ℕ :=
  sInf {k | Feasible s q k}

open Filter Topology in
/-- **Conjecture 3.4, limiting assertion**: for `s = ±1`, `A_s^disc(q)/√(2q+1) → A_s(1)`. -/
theorem conjecture_3_4 {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun q : ℕ => (discConst s q : ℝ) / √(2 * q + 1)) atTop (𝓝 (signConst s)) :=
  sorry

end Research.SignUncertainty
