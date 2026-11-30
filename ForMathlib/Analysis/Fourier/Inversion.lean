module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Fourier.Inversion

/-!
# The Fourier transform applied twice

In a finite-dimensional real inner product space, the Fourier transform applied twice is the
reflection: `𝓕 (𝓕 f) v = f (-v)` if `f` and `𝓕 f` are integrable and `f` is continuous at
`-v`. This follows from the Fourier inversion formula
`MeasureTheory.Integrable.fourierInv_fourier_eq`, since `𝓕⁻ g v = 𝓕 g (-v)`. For even `f` it
gives `𝓕 (𝓕 f) = f`.

Upstream target: `Mathlib/Analysis/Fourier/Inversion.lean`, after
`Continuous.fourier_fourierInv_eq`.

## Main results

* `MeasureTheory.Integrable.fourier_fourier_eq`: `𝓕 (𝓕 f) v = f (-v)` at a point `v` such that
  `f` is continuous at `-v`.
* `Continuous.fourier_fourier_eq`: `𝓕 (𝓕 f) = fun v ↦ f (-v)` for continuous `f`.
* `MeasureTheory.Integrable.fourier_fourier_eq_of_even`, `Continuous.fourier_fourier_eq_of_even`:
  the versions `𝓕 (𝓕 f) v = f v` and `𝓕 (𝓕 f) = f` for even `f`.
-/

public section

open MeasureTheory Real

open scoped FourierTransform

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : V → E}

/-- **Fourier inversion formula**, applying the Fourier transform twice: if a function `f` on a
finite-dimensional real inner product space is integrable, and its Fourier transform `𝓕 f` is
also integrable, then `𝓕 (𝓕 f) v = f (-v)` whenever `f` is continuous at `-v`. -/
theorem MeasureTheory.Integrable.fourier_fourier_eq (hf : Integrable f) (h'f : Integrable (𝓕 f))
    {v : V} (hv : ContinuousAt f (-v)) : 𝓕 (𝓕 f) v = f (-v) := by
  rw [← hf.fourierInv_fourier_eq h'f hv, fourierInv_eq_fourier_neg, neg_neg]

/-- **Fourier inversion formula**, applying the Fourier transform twice: if a function `f` on a
finite-dimensional real inner product space is continuous and integrable, and its Fourier
transform `𝓕 f` is also integrable, then `𝓕 (𝓕 f) = fun v ↦ f (-v)`. -/
theorem Continuous.fourier_fourier_eq (h : Continuous f) (hf : Integrable f)
    (h'f : Integrable (𝓕 f)) : 𝓕 (𝓕 f) = fun v ↦ f (-v) := by
  ext v
  exact hf.fourier_fourier_eq h'f h.continuousAt

/-- **Fourier inversion formula** for even functions: if an even function `f` on a
finite-dimensional real inner product space is integrable, and its Fourier transform `𝓕 f` is
also integrable, then `𝓕 (𝓕 f) v = f v` whenever `f` is continuous at `v`. -/
theorem MeasureTheory.Integrable.fourier_fourier_eq_of_even (hf : Integrable f)
    (h'f : Integrable (𝓕 f)) (he : f.Even) {v : V} (hv : ContinuousAt f v) :
    𝓕 (𝓕 f) v = f v := by
  have hv' : ContinuousAt f (-v) := by
    have h : ContinuousAt (fun x ↦ f (-x)) (-v) :=
      (neg_neg v ▸ hv).comp continuous_neg.continuousAt
    rwa [funext he] at h
  rw [hf.fourier_fourier_eq h'f hv', he v]

/-- **Fourier inversion formula** for even functions: if an even function `f` on a
finite-dimensional real inner product space is continuous and integrable, and its Fourier
transform `𝓕 f` is also integrable, then `𝓕 (𝓕 f) = f`. -/
theorem Continuous.fourier_fourier_eq_of_even (h : Continuous f) (hf : Integrable f)
    (h'f : Integrable (𝓕 f)) (he : f.Even) : 𝓕 (𝓕 f) = f := by
  rw [h.fourier_fourier_eq hf h'f, funext he]
