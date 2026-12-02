import Mathlib
import VersoBlueprint

/-!
# Sign uncertainty: continuous and discrete constants

Definitions for the one-dimensional sign uncertainty principles, as in §1 of the manuscript
*Discrete sign uncertainty constants*, (1.1)–(1.7). Numbers without a paper name refer to the
manuscript. The constants come from Gonçalves, Oliveira e Silva and Ramos, *New sign uncertainty
principles*, Discrete Analysis 2023 (arXiv:2003.10771v4): the continuous one from their §1, the
discrete one from their §3.1 (their Problem 3.1 and Conjecture 3.4).

* `signRadius g` is `r(g) = inf {r > 0 : g(x) ≥ 0 whenever |x| ≥ r}`.
* `Admissible s f` is membership of `f` in the class `𝒜_s(1)`.
* `signConst s` is `A_s(1) = inf_{f ∈ 𝒜_s(1)} √(r(f) r(s f̂))`.
* `udft q f` is the unitary DFT (1.4) of a real function on `ℤ/(2q+1)`: `(2q+1)^{-1/2}` times
  Mathlib's `ZMod.dft`.
* `DiscAdmissible s q f`, `Feasible s q k` and `discConst s q` are the class (1.5), the condition
  `k_s(f) ≤ k` of (1.6) and the constant `A_s^disc(q)` of (1.7), for functions on `ℤ/(2q+1)`.
* `dft q v`, `DiscAdmissibleVec s q v` and `FeasibleVec s q k` are their counterparts for vectors
  `v : ℤ → ℝ` read at the representatives `-q, …, q`, with the cosine form of the transform. The
  proofs use these; `feasible_iff_feasibleVec` (`Discrete/DFT.lean`) shows that they agree.

The sign `s ∈ {+1, -1}` is a real number; results assume `s = 1 ∨ s = -1`.
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform

namespace SignUncertainty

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

/-- The real part of the Fourier transform `f̂(ξ) = ∫ f(x) e^{-2πixξ} dx` of a real function,
where `𝓕` is Mathlib's Fourier transform, with the normalization (1.1) of the manuscript. For an
even real integrable `f` it is the whole transform (`fourierC_eq_cosTransform` in
`WeakFourier.lean`). -/
noncomputable def fourierRe (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (𝓕 (fun x ↦ (f x : ℂ)) ξ).re

set_option doc.verso true in
/-- The class $`\mathscr A_s(1)` of §1, with $`d = 1`: nonzero real even functions $`f` with
$`f, \hat f \in L^1(\mathbb R)` such that $`f` is eventually nonnegative while $`\hat f(0) \le 0`,
and $`s\hat f` is eventually nonnegative while $`sf(0) \le 0`. Pointwise values refer to the
continuous representative, so Lean requires $`f` to be continuous. -/
@[blueprint "eqn:def-Ad.class" (autoDeps := true)]
structure Admissible (s : ℝ) (f : ℝ → ℝ) : Prop where
  /-- $`f` is not identically zero. -/
  ne_zero : f ≠ 0
  /-- $`f` is the continuous representative of its $`L^1` class. -/
  continuous : Continuous f
  /-- $`f` is even; equivalently $`\hat f` is real-valued. -/
  even : ∀ x, f (-x) = f x
  /-- $`f \in L^1`. -/
  integrable : Integrable f
  /-- $`\hat f \in L^1`. -/
  integrable_fourier : Integrable (fourierRe f)
  /-- $`f` is eventually nonnegative. -/
  eventuallyNonneg : EventuallyNonneg f
  /-- $`s\hat f` is eventually nonnegative. -/
  eventuallyNonneg_fourier : EventuallyNonneg (s • fourierRe f)
  /-- $`\hat f(0) \le 0`. -/
  fourier_zero_nonpos : fourierRe f 0 ≤ 0
  /-- $`s f(0) \le 0`. -/
  origin : s * f 0 ≤ 0

set_option doc.verso true in
/-- The sign uncertainty constant (1.3) for $`d = 1`,
$`\mathrm A_s(1) = \inf_{f \in \mathscr A_s(1)} \sqrt{r(f)\,r(s\hat f)}`. -/
@[blueprint "eqn:def-Ad" (autoDeps := true)]
noncomputable def signConst (s : ℝ) : ℝ :=
  sInf ((fun f ↦ √(signRadius f * signRadius (s • fourierRe f))) '' {f | Admissible s f})

lemma signConst_nonneg (s : ℝ) : 0 ≤ signConst s := Real.sInf_nonneg <| by simp

/-! ### The discrete problem -/

set_option doc.verso true in
/-- The discrete Fourier transform (1.4) on $`\mathbb Z/N\mathbb Z`, $`N = 2q + 1`, of a real
function $`f`,
$$`\hat f(n) = \frac{1}{\sqrt N}\sum_{m \in \mathbb Z/N\mathbb Z} f(m)e^{-2\pi imn/N}.`
Mathlib's {lit}`ZMod.dft` is the same sum without the factor $`N^{-1/2}`; it acts on complex
functions, so $`f` is coerced to $`\mathbb C`. Only real functions occur here. -/
@[blueprint "eqn:dft" (autoDeps := true)]
noncomputable def udft (q : ℕ) (f : ZMod (2 * q + 1) → ℝ) : ZMod (2 * q + 1) → ℂ :=
  (√(2 * q + 1) : ℂ)⁻¹ • ZMod.dft fun m ↦ (f m : ℂ)

set_option doc.verso true in
/-- The class $`\mathscr A_s^{\mathrm{disc}}(q)` of (1.5): real even
$`f : \mathbb Z/N\mathbb Z \to \mathbb R` with $`sf(0) \le 0`, $`\hat f(0) \le 0`,
$`f(\pm q) \ge 1` and $`s\hat f(\pm q) \ge 1`. The transform of a real even function is real, and
Lean states its conditions on the real part. By evenness, the conditions at $`\pm q` are stated
at $`q`. -/
@[blueprint "eqn:defAdiscsp" (autoDeps := true)]
structure DiscAdmissible (s : ℝ) (q : ℕ) (f : ZMod (2 * q + 1) → ℝ) : Prop where
  /-- $`f` is even. -/
  even : ∀ n, f (-n) = f n
  /-- $`sf(0) \le 0`. -/
  origin : s * f 0 ≤ 0
  /-- $`\hat f(0) \le 0`. -/
  dft_origin : (udft q f 0).re ≤ 0
  /-- $`f(q) \ge 1`. -/
  endpoint : 1 ≤ f q
  /-- $`s\hat f(q) \ge 1`. -/
  dft_endpoint : 1 ≤ s * (udft q f q).re

/-- The tail condition with cutoff `k`: `f(n) ≥ 0` and `s f̂(n) ≥ 0` for the representatives
`n` with `k ≤ |n| ≤ q`. -/
def TailNonneg (s : ℝ) (q k : ℕ) (f : ZMod (2 * q + 1) → ℝ) : Prop :=
  ∀ n : ℤ, k ≤ |n| → |n| ≤ q → 0 ≤ f n ∧ 0 ≤ s * (udft q f n).re

set_option doc.verso true in
/-- The condition $`k_s(f) \le k` of (1.6): some $`f \in \mathscr A_s^{\mathrm{disc}}(q)` has
$`k_s(f) \le k`, that is, $`f(n) \ge 0` and $`s\hat f(n) \ge 0` for all $`k \le |n| \le q`. -/
@[blueprint "eqn:def-disc-last-sign-change" (autoDeps := true)]
def Feasible (s : ℝ) (q k : ℕ) : Prop :=
  ∃ f : ZMod (2 * q + 1) → ℝ, DiscAdmissible s q f ∧ TailNonneg s q k f

set_option doc.verso true in
/-- The discrete sign uncertainty constant (1.7),
$`\mathrm A_s^{\mathrm{disc}}(q) = \min\{k_s(f) : f \in \mathscr A_s^{\mathrm{disc}}(q)\}`. If the
class is empty, the manuscript sets $`+\infty` and Lean gets $`0`. The theorems below concern
$`q` for which the class is nonempty. -/
@[blueprint "eqn:def-disc-sup-const" (autoDeps := true)]
noncomputable def discConst (s : ℝ) (q : ℕ) : ℕ :=
  sInf {k | Feasible s q k}

/-! ### Vectors on `ℤ`

The proofs represent a function on `ℤ/(2q+1)` by a vector `v : ℤ → ℝ`, of which only the values
at the representatives `-q, …, q` enter, and use the cosine form `dft` of the transform. For even
vectors it agrees with `udft` (`udft_eq_dft`), and `feasible_iff_feasibleVec` shows that vectors
give the same feasibility as the definitions above. -/

/-- The centered residues `{-q, …, q}` representing `ℤ/(2q+1)`. -/
def residues (q : ℕ) : Finset ℤ :=
  Finset.Icc (-(q : ℤ)) q

/-- The mesh `Δ = (2q+1)^{-1/2}`. -/
noncomputable def mesh (q : ℕ) : ℝ :=
  (√(2 * q + 1))⁻¹

set_option doc.verso true in
/-- The cosine form of the transform (1.4), for vectors $`v : \mathbb Z \to \mathbb R` read at the
representatives $`-q, \ldots, q`:
$$`\hat v(n) = \frac{1}{\sqrt N}\sum_{m=-q}^{q} v(m)\cos(2\pi mn/N).`
For even $`v` it is the transform {uses "eqn:dft"}[] of the function that $`v` defines on
$`\mathbb Z/N\mathbb Z` ({lit}`udft_eq_dft`). -/
@[blueprint "eqn:dft.cosine" (autoDeps := true)]
noncomputable def dft (q : ℕ) (v : ℤ → ℝ) (k : ℤ) : ℝ :=
  mesh q * ∑ n ∈ residues q, v n * Real.cos (2 * π * n * k / (2 * q + 1))

/-- The class (1.5) for vectors: `v` even, `s v(0) ≤ 0`, `v̂(0) ≤ 0`, `v(q) ≥ 1` and
`s v̂(q) ≥ 1`, with the cosine form `dft`. -/
structure DiscAdmissibleVec (s : ℝ) (q : ℕ) (v : ℤ → ℝ) : Prop where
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

/-- The tail condition for vectors: `v(n) ≥ 0` and `s v̂(n) ≥ 0` for `k ≤ |n| ≤ q`. -/
def TailNonnegVec (s : ℝ) (q k : ℕ) (v : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, k ≤ |n| → |n| ≤ q → 0 ≤ v n ∧ 0 ≤ s * dft q v n

set_option doc.verso true in
/-- The condition {uses "eqn:def-disc-last-sign-change"}[(1.6)] for vectors: some vector in the
class (1.5) has $`v(n) \ge 0` and $`s\hat v(n) \ge 0` for all $`k \le |n| \le q`, with the cosine
form of the transform. -/
@[blueprint "eqn:def-disc-last-sign-change.vectors" (autoDeps := true)]
def FeasibleVec (s : ℝ) (q k : ℕ) : Prop :=
  ∃ v : ℤ → ℝ, DiscAdmissibleVec s q v ∧ TailNonnegVec s q k v

end SignUncertainty
