module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import ForMathlib.Analysis.Fourier.Inversion

/-!
# The Fourier transform of a Schwartz function applied twice

For a Schwartz function `f`, the Fourier transform applied twice is the reflection,
`𝓕 (𝓕 f) v = f (-v)`; in particular `𝓕 (𝓕 f) = f` for even `f`. These are the Schwartz
versions of `MeasureTheory.Integrable.fourier_fourier_eq` and
`Continuous.fourier_fourier_eq_of_even` (in `ForMathlib.Analysis.Fourier.Inversion`).

Upstream target: `Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean`, after
`SchwartzMap.instFourierInvPair`.

## Main results

* `SchwartzMap.fourier_fourier_apply`: `𝓕 (𝓕 f) v = f (-v)`.
* `SchwartzMap.fourier_fourier_of_even`: `𝓕 (𝓕 f) = f` for even `f`.
-/

public section

open scoped FourierTransform SchwartzMap

namespace SchwartzMap

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The Fourier transform of a Schwartz function applied twice is the reflection:
`𝓕 (𝓕 f) v = f (-v)`. -/
theorem fourier_fourier_apply (f : 𝓢(V, E)) (v : V) : 𝓕 (𝓕 f) v = f (-v) := by
  rw [fourier_coe, fourier_coe]
  exact f.integrable.fourier_fourier_eq (𝓕 f).integrable f.continuous.continuousAt

/-- The Fourier transform of an even Schwartz function applied twice is the function itself. -/
theorem fourier_fourier_of_even {f : 𝓢(V, E)} (hf : (f : V → E).Even) : 𝓕 (𝓕 f) = f := by
  ext v
  rw [fourier_fourier_apply, hf v]

end SchwartzMap
