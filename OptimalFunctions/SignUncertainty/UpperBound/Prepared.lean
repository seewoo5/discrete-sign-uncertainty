import OptimalFunctions.SignUncertainty.Discrete.Poisson
/-!
# Prepared functions

The functions of Proposition 2.2 of the manuscript, which are the input of the proof of
Proposition 3.1, for either sign: a real even `s`-eigenfunction of the Fourier transform with a
strict origin sign and strictly positive tails. The positive
sign obtains prepared functions from the strict-origin approximation of the regularity paper
(`Upper.lean`); the negative sign obtains them from the explicit extremal function of `A₋(1)`
(`MinusPrepared.lean`, `MinusValue.lean`).
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform

namespace Research.SignUncertainty

set_option doc.verso true in
/-- The properties of Proposition 2.2 for the sign $`s` at the radius $`R`: $`h` is continuous
and even, $`|h(x)| \le C/(1+x^2)` for some $`C`, $`\hat h = sh`, $`sh(0) < 0`, and $`h(x) > 0`
for $`|x| \ge R`. -/
@[blueprint "prop:strict-sup.prepared" (autoDeps := true)]
structure Prepared (s R : ℝ) (f : ℝ → ℝ) : Prop where
  /-- $`f` is even. -/
  even : ∀ x, f (-x) = f x
  /-- $`f` is continuous. -/
  continuous : Continuous f
  /-- $`|f(x)| \le C/(1+x^2)` for some $`C`. -/
  decay : ∃ C, Decay f C
  /-- $`\hat f = s f`. -/
  eigen : ∀ ξ, 𝓕 (fun x => (f x : ℂ)) ξ = s * f ξ
  /-- The strict origin sign $`s f(0) < 0`. -/
  origin : s * f 0 < 0
  /-- $`f(x) > 0` for $`|x| \ge R`. -/
  tail : ∀ x, R ≤ |x| → 0 < f x

/-- Prepared functions exist for every radius `R > A_s(1)`. -/
def PreparedApprox (s : ℝ) : Prop := ∀ R, signConst s < R → ∃ f, Prepared s R f

end Research.SignUncertainty
