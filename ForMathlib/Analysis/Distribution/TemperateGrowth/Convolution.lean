module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import ForMathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Temperate growth of convolutions

The convolution of an integrable function `f : ℝ → E` with a smooth function `g : ℝ → E'` with
compact support has bounded derivatives of all orders, since
`‖iteratedDeriv n (f ⋆[L, μ] g) x‖ ≤ ‖L‖ * (∫ t, ‖f t‖ ∂μ) * ⨆ y, ‖iteratedDeriv n g y‖`.
In particular it has temperate growth.

Upstream target: new file `Mathlib/Analysis/Distribution/TemperateGrowth/Convolution.lean`.
Neither `Mathlib/Analysis/Distribution/TemperateGrowth.lean` nor
`Mathlib/Analysis/Calculus/ContDiff/Convolution.lean` imports the other, and adding such an import
would make temperate growth depend on convolutions (or the converse).

## Main results

* `HasCompactSupport.hasTemperateGrowth_convolution_right`: `f ⋆[L, μ] g` has temperate growth if
  `f` is integrable and `g` is smooth with compact support.
* `HasCompactSupport.hasTemperateGrowth_convolution_left`: the same result when `f` is smooth with
  compact support and `g` is integrable.

## TODO

Mathlib would want these results for functions on a real normed space `G` instead of `ℝ`. The
proof here uses the one-variable formula `HasCompactSupport.iteratedDeriv_convolution_right`. The
general case needs the corresponding formula for `iteratedFDeriv ℝ n (f ⋆[L, μ] g)`, which
Mathlib lacks.
-/

public section

open MeasureTheory MeasureTheory.Measure

open scoped Convolution ContDiff

variable {E E' F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (L : E →L[ℝ] E' →L[ℝ] F)
variable {μ : Measure ℝ} [IsAddLeftInvariant μ] [SFinite μ] {f : ℝ → E} {g : ℝ → E'}

/-- The convolution of an integrable function with a smooth function with compact support has
temperate growth. In fact all its derivatives are bounded. -/
theorem HasCompactSupport.hasTemperateGrowth_convolution_right (hcg : HasCompactSupport g)
    (hf : Integrable f μ) (hg : ContDiff ℝ ∞ g) : (f ⋆[L, μ] g).HasTemperateGrowth := by
  refine ⟨hcg.contDiff_convolution_right L hf.locallyIntegrable hg, fun n ↦ ?_⟩
  have hgn : ContDiff ℝ n g := hg.of_le (mod_cast le_top)
  obtain ⟨M, hM⟩ := (hgn.continuous_iteratedDeriv' n).bounded_above_of_compact_support
    (hcg.iteratedDeriv n)
  refine ⟨0, ‖L‖ * (∫ t, ‖f t‖ ∂μ) * M, fun x ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, pow_zero, mul_one,
    hcg.iteratedDeriv_convolution_right L hf.locallyIntegrable hgn, convolution_def,
    ← integral_const_mul, ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((hf.norm.const_mul _).mul_const _)
    (.of_forall fun t ↦ L.le_of_opNorm₂_le_of_le le_rfl le_rfl (hM _))

/-- The convolution of a smooth function with compact support with an integrable function has
temperate growth. In fact all its derivatives are bounded. -/
theorem HasCompactSupport.hasTemperateGrowth_convolution_left [IsNegInvariant μ]
    (hcf : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (hg : Integrable g μ) :
    (f ⋆[L, μ] g).HasTemperateGrowth := by
  rw [← convolution_flip]
  exact hcf.hasTemperateGrowth_convolution_right L.flip hg hf
