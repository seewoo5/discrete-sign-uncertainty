module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The `L²` inner product of `MemLp.toLp`

If `f` and `g` are square integrable functions, the inner product in `L²` of their classes
`hf.toLp f` and `hg.toLp g` is `∫ a, ⟪f a, g a⟫_𝕜 ∂μ`. This is `MeasureTheory.L2.inner_def` combined
with `MemLp.coeFn_toLp`; Mathlib has the analogous statements for bounded continuous functions
(`BoundedContinuousFunction.inner_toLp`), continuous functions on a compact space
(`ContinuousMap.inner_toLp`) and Schwartz functions (`SchwartzMap.inner_toL2_toL2_eq`), but not for
`MemLp.toLp`.

Upstream target: `Mathlib/MeasureTheory/Function/L2Space.lean`, section `InnerProductSpace` of
namespace `MeasureTheory.L2`, after `L2.inner_def`.

## Main results

* `MeasureTheory.L2.inner_toLp_left`: `⟪hf.toLp f, g⟫_𝕜 = ∫ a, ⟪f a, g a⟫_𝕜 ∂μ`.
* `MeasureTheory.L2.inner_toLp_right`: `⟪f, hg.toLp g⟫_𝕜 = ∫ a, ⟪f a, g a⟫_𝕜 ∂μ`.
* `MeasureTheory.L2.inner_toLp_toLp`: `⟪hf.toLp f, hg.toLp g⟫_𝕜 = ∫ a, ⟪f a, g a⟫_𝕜 ∂μ`.
-/

public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory.L2

variable {α E 𝕜 : Type*} [RCLike 𝕜] {m : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The `L²` inner product of the class of a square integrable function `f` with an element `g`
of `L²` is the integral of the pointwise inner product. -/
theorem inner_toLp_left {f : α → E} (hf : MemLp f 2 μ) (g : α →₂[μ] E) :
    ⟪hf.toLp f, g⟫_𝕜 = ∫ a, ⟪f a, g a⟫_𝕜 ∂μ :=
  (inner_def _ _).trans <| integral_congr_ae <| by
    filter_upwards [hf.coeFn_toLp] with a ha
    rw [ha]

/-- The `L²` inner product of an element `f` of `L²` with the class of a square integrable
function `g` is the integral of the pointwise inner product. -/
theorem inner_toLp_right (f : α →₂[μ] E) {g : α → E} (hg : MemLp g 2 μ) :
    ⟪f, hg.toLp g⟫_𝕜 = ∫ a, ⟪f a, g a⟫_𝕜 ∂μ :=
  (inner_def _ _).trans <| integral_congr_ae <| by
    filter_upwards [hg.coeFn_toLp] with a ha
    rw [ha]

/-- The `L²` inner product of the classes of two square integrable functions `f` and `g` is the
integral of their pointwise inner product. -/
theorem inner_toLp_toLp {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_𝕜 = ∫ a, ⟪f a, g a⟫_𝕜 ∂μ :=
  (inner_toLp_left hf _).trans <| integral_congr_ae <| by
    filter_upwards [hg.coeFn_toLp] with a ha
    rw [ha]

end MeasureTheory.L2
