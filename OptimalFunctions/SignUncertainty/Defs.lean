import Mathlib
import VersoBlueprint

/-!
# Sign uncertainty: continuous and discrete constants

Definitions for the one-dimensional sign uncertainty principles of
Gonçalves, Oliveira e Silva and Ramos, *New sign uncertainty principles*,
Discrete Analysis 2023 (arXiv:2003.10771v4), equations (1.1)–(1.3) and §3.1
(Problem 3.1, Conjecture 3.4).

* `signRadius g` is `r(g) = inf {r > 0 : g(x) ≥ 0 whenever |x| ≥ r}`.
* `Admissible s f` is membership of `f` in the class `𝒜_s(1)`.
* `signConst s` is `A_s(1) = inf_{f ∈ 𝒜_s(1)} √(r(f) r(s f̂))`.
* `dft q v` is the unitary DFT on the centered residues `-q, …, q` of `ℤ/(2q+1)`,
  written (as in §3.1 of the paper) in its cosine form, valid for even vectors.
* `Feasible s q k` is `s`-feasibility of the pair `(k, q)` (Definition 3.2).
* `discConst s q` is `A_s^disc(q)` (Problem 3.1).

The sign `s ∈ {+1, -1}` is a real number; results assume `s = 1 ∨ s = -1`.
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform

namespace Research.SignUncertainty

/-! ### The continuous problem -/

set_option doc.verso true in
/-- The last sign change radius (1.2),
$`r(f) = \inf\{r \ge 0 : f(x) \ge 0 \text{ whenever } |x| \ge r\}`. Lean takes the infimum over
$`r > 0`, which gives the same value. -/
@[blueprint "eqn:rf" (autoDeps := true)]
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
Fourier transform (`fourierC_eq_cosTransform` in `WeakFourier.lean`). -/
noncomputable def fourierRe (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (fourierC f ξ).re

set_option doc.verso true in
/-- The class $`\mathscr A_s(1)` of §1, with $`d = 1`: nonzero real even functions $`f` with
$`f, \hat f \in L^1(\mathbb R)` such that $`f` is eventually nonnegative while $`\hat f(0) \le 0`,
and $`s\hat f` is eventually nonnegative while $`sf(0) \le 0`. Pointwise values refer to the
continuous representative, so Lean requires $`f` to be continuous. -/
@[blueprint "eqn:def-Ad.class" (autoDeps := true)]
structure Admissible (s : ℝ) (f : ℝ → ℝ) : Prop where
  /-- $`f` is not identically zero. -/
  ne_zero : ∃ x, f x ≠ 0
  /-- $`f` is the continuous representative of its $`L^1` class. -/
  continuous : Continuous f
  /-- $`f` is even; equivalently $`\hat f` is real-valued. -/
  even : ∀ x, f (-x) = f x
  /-- $`f \in L^1`. -/
  integrable : Integrable f
  /-- $`\hat f \in L^1`. -/
  integrable_fourier : Integrable (fourierC f)
  /-- $`f` is eventually nonnegative. -/
  eventuallyNonneg : EventuallyNonneg f
  /-- $`s\hat f` is eventually nonnegative. -/
  eventuallyNonneg_fourier : EventuallyNonneg fun ξ => s * fourierRe f ξ
  /-- $`\hat f(0) \le 0`. -/
  fourier_zero_nonpos : fourierRe f 0 ≤ 0
  /-- $`s f(0) \le 0`. -/
  origin : s * f 0 ≤ 0

set_option doc.verso true in
/-- The sign uncertainty constant (1.3) for $`d = 1`,
$`\mathrm A_s(1) = \inf_{f \in \mathscr A_s(1)} \sqrt{r(f)\,r(s\hat f)}`. -/
@[blueprint "eqn:def-Ad" (autoDeps := true)]
noncomputable def signConst (s : ℝ) : ℝ :=
  sInf ((fun f => √(signRadius f * signRadius fun ξ => s * fourierRe f ξ)) '' {f | Admissible s f})

lemma signConst_nonneg (s : ℝ) : 0 ≤ signConst s := Real.sInf_nonneg <| by simp

/-! ### The discrete problem -/

/-- The centered residues `{-q, …, q}` representing `ℤ/(2q+1)`. -/
def residues (q : ℕ) : Finset ℤ :=
  Finset.Icc (-(q : ℤ)) q

/-- The mesh `Δ = (2q+1)^{-1/2}`. -/
noncomputable def mesh (q : ℕ) : ℝ :=
  (√(2 * q + 1))⁻¹

set_option doc.verso true in
/-- The discrete Fourier transform (1.4) on $`\mathbb Z/N\mathbb Z`, $`N = 2q + 1`, on the
representatives $`-q, \ldots, q`. Lean defines it for real functions by its cosine form
$$`\hat f(n) = \frac{1}{\sqrt N}\sum_{m=-q}^{q} f(m)\cos(2\pi mn/N),`
which equals $`N^{-1/2}\sum_m f(m)e^{-2\pi imn/N}` when $`f` is even ({lit}`dft_eq_complex`). -/
@[blueprint "eqn:dft" (autoDeps := true)]
noncomputable def dft (q : ℕ) (v : ℤ → ℝ) (k : ℤ) : ℝ :=
  mesh q * ∑ n ∈ residues q, v n * Real.cos (2 * π * n * k / (2 * q + 1))

set_option doc.verso true in
/-- The class $`\mathscr A_s^{\mathrm{disc}}(q)` of (1.5): real even $`f` with $`sf(0) \le 0`,
$`\hat f(0) \le 0`, $`f(\pm q) \ge 1` and $`s\hat f(\pm q) \ge 1`. By evenness, Lean states the
last two conditions at $`q` only. -/
@[blueprint "eqn:defAdiscsp" (autoDeps := true)]
structure DiscAdmissible (s : ℝ) (q : ℕ) (v : ℤ → ℝ) : Prop where
  /-- $`f` is even. -/
  even : ∀ n, v (-n) = v n
  /-- $`sf(0) \le 0`. -/
  origin : s * v 0 ≤ 0
  /-- $`\hat f(0) \le 0`. -/
  dft_origin : dft q v 0 ≤ 0
  /-- $`f(q) \ge 1`. -/
  endpoint : 1 ≤ v q
  /-- $`s\hat f(q) \ge 1`. -/
  dft_endpoint : 1 ≤ s * dft q v q

/-- The tail condition with cutoff `k`: `v(n) ≥ 0` and `s v̂(n) ≥ 0` for `k ≤ |n| ≤ q`. -/
def TailNonneg (s : ℝ) (q k : ℕ) (v : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, k ≤ |n| → |n| ≤ q → 0 ≤ v n ∧ 0 ≤ s * dft q v n

set_option doc.verso true in
/-- The condition $`k_s(f) \le k` of (1.6): some $`f \in \mathscr A_s^{\mathrm{disc}}(q)` has
$`k_s(f) \le k`, that is, $`f(n) \ge 0` and $`s\hat f(n) \ge 0` for all $`k \le |n| \le q`. -/
@[blueprint "eqn:def-disc-last-sign-change" (autoDeps := true)]
def Feasible (s : ℝ) (q k : ℕ) : Prop :=
  ∃ v : ℤ → ℝ, DiscAdmissible s q v ∧ TailNonneg s q k v

set_option doc.verso true in
/-- The discrete sign uncertainty constant (1.7),
$`\mathrm A_s^{\mathrm{disc}}(q) = \min\{k_s(f) : f \in \mathscr A_s^{\mathrm{disc}}(q)\}`. If the
class is empty, the paper sets $`+\infty` and Lean gets $`0`. The theorems below concern $`q` for
which the class is nonempty. -/
@[blueprint "eqn:def-disc-sup-const" (autoDeps := true)]
noncomputable def discConst (s : ℝ) (q : ℕ) : ℕ :=
  sInf {k | Feasible s q k}

end Research.SignUncertainty
