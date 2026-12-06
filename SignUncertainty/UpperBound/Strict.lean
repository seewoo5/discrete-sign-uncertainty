import SignUncertainty.Discrete.Poisson
/-!
# Strict functions

The functions of Proposition 2.4 of the manuscript, which the proof of Proposition 3.1 of the
manuscript discretizes. For a sign `s` and a radius `R`, a function `h` is *strict* (`Strict`)
if it is a continuous real even `s`-eigenfunction of the Fourier transform with
`|h(x)| ≤ C/(1+x²)`, the strict origin sign `s h(0) < 0`, and `h(x) > 0` for `|x| ≥ R`.
Proposition 2.4 of the manuscript states that strict functions exist for every `R > A_s(1)`
(`StrictApprox s`).

Its two cases are proved in other files. The case `s = +1` is `strictApprox_plus`
(`UpperBound/Upper.lean`), which adds a Gaussian to a function given by (2.14) of
Gonçalves–Oliveira e Silva–Ramos 2021. The case `s = -1` is `strictApprox_minus`
(`NegativeSign/MinusValue.lean`), which perturbs the extremal function of `A₋(1)`
(`NegativeSign/MinusStrict.lean`). Both cases together are `strictApprox` (`Main.lean`).

Gonçalves–Oliveira e Silva–Ramos 2021: F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos, *On
regularity and mass concentration phenomena for the sign uncertainty principle*, J. Geom. Anal.
31 (2021), arXiv:2003.10765v2.
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform

namespace SignUncertainty

set_option doc.verso true in
/-- The properties of the function $`h` of Proposition 2.4 of the manuscript for the sign $`s`
and the radius $`R`: $`h` is continuous and even, $`|h(x)| \le C/(1+x^2)` for some $`C`,
$`\hat h = sh`, $`sh(0) < 0`, and $`h(x) > 0` for $`|x| \ge R`. -/
@[blueprint "prop:strict-sup.class" (autoDeps := true)]
structure Strict (s R : ℝ) (h : ℝ → ℝ) : Prop where
  /-- $`h` is even. -/
  even : ∀ x, h (-x) = h x
  /-- $`h` is continuous. -/
  continuous : Continuous h
  /-- $`|h(x)| \le C/(1+x^2)` for some $`C`. -/
  decay : ∃ C, Decay h C
  /-- $`\hat h = s h`. -/
  eigen : ∀ ξ, 𝓕 (fun x ↦ (h x : ℂ)) ξ = s * h ξ
  /-- The strict origin sign $`s h(0) < 0`. -/
  origin : s * h 0 < 0
  /-- $`h(x) > 0` for $`|x| \ge R`. -/
  tail : ∀ x, R ≤ |x| → 0 < h x

/-- The conclusion of Proposition 2.4 of the manuscript for the sign `s`: for every radius
`R > A_s(1)` some function `h` is strict for `s` and `R`. -/
def StrictApprox (s : ℝ) : Prop := ∀ R, signConst s < R → ∃ h, Strict s R h

end SignUncertainty
