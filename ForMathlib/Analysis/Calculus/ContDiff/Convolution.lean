module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import ForMathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Iterated derivatives of a convolution in one variable

If `f₀ : 𝕜 → E` is locally integrable and `g₀ : 𝕜 → E'` is `C^n` with compact support, then the
`n`-th derivative of the convolution `f₀ ⋆[L, μ] g₀` is the convolution of `f₀` with the `n`-th
derivative of `g₀`. This iterates `HasCompactSupport.hasDerivAt_convolution_right`.

Upstream target: `Mathlib/Analysis/Calculus/ContDiff/Convolution.lean`, section `Real` (the
one-variable case), after `HasCompactSupport.hasDerivAt_convolution_left`. That file would need
the extra import `Mathlib.Analysis.Calculus.IteratedDeriv.Defs`, which contains
`HasCompactSupport.iteratedDeriv` once `ForMathlib.Analysis.Calculus.IteratedDeriv.Defs`
is upstreamed.

## Main results

* `HasCompactSupport.iteratedDeriv_convolution_right`:
  `iteratedDeriv n (f₀ ⋆[L, μ] g₀) = f₀ ⋆[L, μ] iteratedDeriv n g₀`.
* `HasCompactSupport.iteratedDeriv_convolution_left`:
  `iteratedDeriv n (f₀ ⋆[L, μ] g₀) = iteratedDeriv n f₀ ⋆[L, μ] g₀`.

## TODO

Mathlib would also want the version for functions on a normed space `G`, namely
`iteratedFDeriv 𝕜 n (f ⋆[L, μ] g) = f ⋆[L', μ] iteratedFDeriv 𝕜 n g`, where `L'` is the bilinear
map `(x, m) ↦ (L x).compContinuousMultilinearMap m`. That needs a new proof: an induction on `n`
through `HasCompactSupport.hasFDerivAt_convolution_right` changes the codomain of `g` at every
step, as in the proof of `contDiffOn_convolution_right_with_param_aux`.
-/

public section

open MeasureTheory MeasureTheory.Measure

open scoped Convolution

namespace MeasureTheory

section Real

variable {𝕜 E E' F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
variable {f₀ : 𝕜 → E} {g₀ : 𝕜 → E'}
variable (L : E →L[𝕜] E' →L[𝕜] F)
variable {μ : Measure 𝕜} [IsAddLeftInvariant μ] [SFinite μ]

/-- The `n`-th derivative of the convolution of a locally integrable function `f₀` with a `C^n`
function `g₀` with compact support is the convolution of `f₀` with the `n`-th derivative
of `g₀`. -/
theorem _root_.HasCompactSupport.iteratedDeriv_convolution_right {n : ℕ}
    (hf : LocallyIntegrable f₀ μ) (hcg : HasCompactSupport g₀) (hg : ContDiff 𝕜 n g₀) :
    iteratedDeriv n (f₀ ⋆[L, μ] g₀) = f₀ ⋆[L, μ] iteratedDeriv n g₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hgn, hg1⟩ := contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.1 hg
    rw [iteratedDeriv_succ, ih hgn, iteratedDeriv_succ]
    exact funext fun x ↦ ((hcg.iteratedDeriv n).hasDerivAt_convolution_right L hf hg1 x).deriv

/-- The `n`-th derivative of the convolution of a `C^n` function `f₀` with compact support with a
locally integrable function `g₀` is the convolution of the `n`-th derivative of `f₀`
with `g₀`. -/
theorem _root_.HasCompactSupport.iteratedDeriv_convolution_left [IsNegInvariant μ] {n : ℕ}
    (hcf : HasCompactSupport f₀) (hf : ContDiff 𝕜 n f₀) (hg : LocallyIntegrable g₀ μ) :
    iteratedDeriv n (f₀ ⋆[L, μ] g₀) = iteratedDeriv n f₀ ⋆[L, μ] g₀ := by
  simp +singlePass only [← convolution_flip]
  exact hcf.iteratedDeriv_convolution_right L.flip hg hf

end Real

end MeasureTheory
