module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of `x ↦ (f x : ℂ)`

`MeasureTheory.Integrable.ofReal` gives the integrability of `x ↦ (f x : 𝕜)` for every `RCLike 𝕜`,
with the coercion `ℝ → 𝕜` of `RCLike`. For `𝕜 = ℂ` this coercion is `Complex.ofReal` only after
unfolding instances. On Mathlib `v4.36.0`, when `𝕜` is left to be inferred from a goal written with
`Complex.ofReal`, as in `Real.fourier_fun_add h.ofReal h'.ofReal ξ`, elaboration runs out of
heartbeats, and `rw` does not match the two coercions. The statement below uses `Complex.ofReal`.

Upstream target: `Mathlib/MeasureTheory/Function/L1Space/Integrable.lean`, after
`Integrable.ofReal`.

## Main results

* `MeasureTheory.Integrable.complex_ofReal`: `Integrable f μ → Integrable (fun x ↦ (f x : ℂ)) μ`.
-/

public section

namespace MeasureTheory

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f : α → ℝ}

/-- `Integrable.ofReal` for `ℂ`, with the coercion `Complex.ofReal`. -/
@[fun_prop]
theorem Integrable.complex_ofReal (hf : Integrable f μ) : Integrable (fun x ↦ (f x : ℂ)) μ :=
  hf.ofReal

end MeasureTheory
