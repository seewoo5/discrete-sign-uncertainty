import SignUncertainty.Discrete.Poisson
/-!
# Prepared functions

The functions of Proposition 2.2 of the manuscript, which the proof of Proposition 3.1 of the
manuscript discretizes. For a sign `s` and a radius `R`, a function `f` is *prepared*
(`Prepared`) if it is a continuous real even `s`-eigenfunction of the Fourier transform with
`|f(x)| ≤ C/(1+x²)`, a strict origin sign `s f(0) < 0`, and `f(x) > 0` for `|x| ≥ R`.
Proposition 2.2 of the manuscript states that prepared functions exist for every `R > A_s(1)`
(`PreparedApprox s`).

Its two cases are proved in other files. The case `s = +1` is `preparedApprox_plus`
(`UpperBound/Upper.lean`), which adds a Gaussian to a function given by (2.14) of
Gonçalves–Oliveira e Silva–Ramos 2021. The case `s = -1` is `preparedApprox_minus`
(`NegativeSign/MinusValue.lean`), which perturbs the extremal function of `A₋(1)`
(`NegativeSign/MinusPrepared.lean`). Both cases together are `preparedApprox` (`Main.lean`).

Gonçalves–Oliveira e Silva–Ramos 2021: F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos, *On
regularity and mass concentration phenomena for the sign uncertainty principle*, J. Geom. Anal.
31 (2021), arXiv:2003.10765v2.
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform

namespace SignUncertainty

set_option doc.verso true in
/-- The properties of the function $`h` of Proposition 2.2 of the manuscript for the sign $`s`
and the radius $`R`, written for $`f`: $`f` is continuous and even, $`|f(x)| \le C/(1+x^2)` for
some $`C`, $`\hat f = sf`, $`sf(0) < 0`, and $`f(x) > 0` for $`|x| \ge R`. -/
@[blueprint "prop:strict-sup.prepared" (autoDeps := true)]
structure Prepared (s R : ℝ) (f : ℝ → ℝ) : Prop where
  /-- $`f` is even. -/
  even : ∀ x, f (-x) = f x
  /-- $`f` is continuous. -/
  continuous : Continuous f
  /-- $`|f(x)| \le C/(1+x^2)` for some $`C`. -/
  decay : ∃ C, Decay f C
  /-- $`\hat f = s f`. -/
  eigen : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = s * f ξ
  /-- The strict origin sign $`s f(0) < 0`. -/
  origin : s * f 0 < 0
  /-- $`f(x) > 0` for $`|x| \ge R`. -/
  tail : ∀ x, R ≤ |x| → 0 < f x

/-- The conclusion of Proposition 2.2 of the manuscript for the sign `s`: for every radius
`R > A_s(1)` some function is prepared for `s` and `R`. -/
def PreparedApprox (s : ℝ) : Prop := ∀ R, signConst s < R → ∃ f, Prepared s R f

end SignUncertainty
