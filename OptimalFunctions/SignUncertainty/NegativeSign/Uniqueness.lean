import ForMathlib.Analysis.Fourier.UncertaintyPrinciple
import OptimalFunctions.SignUncertainty.Discrete.Poisson
/-!
# A function and its Fourier transform cannot both vanish near infinity

Let `f` be continuous, with `f(x) = 0` for `|x| ≥ X` and `f̂(ξ) = 0` for `|ξ| ≥ X`. For
`T > 2X`, Poisson summation on `Tℤ` writes the `T`-periodization of `f` as a trigonometric
polynomial. It vanishes on an interval, hence everywhere by the identity theorem for analytic
functions, and it equals `f` on `(-T/2, T/2)`. So `f = 0`. The argument is
`HasCompactSupport.eq_zero_of_hasCompactSupport_fourier` (`ForMathlib`); this file restates it
for a real `f` vanishing on `|x| ≥ X`.
-/

open MeasureTheory Real
open Informal
open scoped FourierTransform

namespace Research.SignUncertainty

set_option doc.verso true in
/-- A continuous $`f` with $`f = 0` on $`|x| \ge X` and $`\hat f = 0` on $`|\xi| \ge X` is zero. -/
@[blueprint "cite:GoncalvesOliveiraRamos2023.minus-lower.uniqueness" (autoDeps := true)]
theorem eq_zero_of_compact_support_fourier {f : ℝ → ℝ} (hc : Continuous f) {X : ℝ}
    (hf : ∀ x, X ≤ |x| → f x = 0) (hF : ∀ ξ, X ≤ |ξ| → 𝓕 (fun x => (f x : ℂ)) ξ = 0) (x : ℝ) :
    f x = 0 := by
  have hX : ∀ g : ℝ → ℂ, (∀ x, X ≤ |x| → g x = 0) → HasCompactSupport g := fun g hg =>
    .intro (isCompact_closedBall 0 X) fun y hy => hg y (le_of_lt (by simpa using hy))
  simpa using congrFun (HasCompactSupport.eq_zero_of_hasCompactSupport_fourier
    (hX _ fun y hy => by simp [hf y hy]) (by fun_prop) (hX _ hF)) x

end Research.SignUncertainty
