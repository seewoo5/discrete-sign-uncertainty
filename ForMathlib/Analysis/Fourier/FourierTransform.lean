module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Elementary properties of the Fourier transform of functions

Let `V` be a finite-dimensional real inner product space and `E` a complex normed space. This
file collects elementary identities for the Fourier transform `𝓕 f w = ∫ v, 𝐞 (-⟪v, w⟫) • f v`
of a function `f : V → E`.

* Linearity. Mathlib has `VectorFourier.fourierIntegral_add` and
  `VectorFourier.fourierIntegral_const_smul`, but `V → E` carries no `FourierAdd` instance, since
  additivity needs integrability. We state additivity for integrable functions, both for
  `f + g` and in the pointwise form `𝓕 (fun v ↦ f v + g v) w`, and the unconditional statements
  for `0`, `-f` and `c • f`.
* Dilation: `𝓕 (fun v ↦ f (c • v)) w = |(c ^ finrank ℝ V)⁻¹| • 𝓕 f (c⁻¹ • w)` for `c ≠ 0`.
* Reflection: `𝓕 (fun v ↦ f (-v)) w = 𝓕 f (-w)`. Hence the Fourier transform of an even (odd)
  function is even (odd), and for even `f` the inverse Fourier transform is `𝓕 f`.
* The Fourier transform of an even integrable function is its cosine transform.
* The multiplication formula `𝓕 (fun v ↦ 𝓕 k v • f v) w = ∫ u, k u • 𝓕 f (w + u)`.

Upstream target: `Mathlib/Analysis/Fourier/FourierTransform.lean`, section `Real`, after
`Real.fourier_real_eq_integral_exp_smul`.

## Main results

* `Real.fourier_add`, `Real.fourier_sub`, `Real.fourier_sum`: additivity on integrable functions;
  `Real.fourier_fun_add`, `Real.fourier_fun_sub`, `Real.fourier_fun_sum` are the pointwise forms.
* `Real.fourier_zero`, `Real.fourier_neg`, `Real.fourier_const_smul`, `Real.fourier_const_mul`.
* `Real.fourier_comp_smul`, `Real.fourier_comp_mul_left`, `Real.fourier_comp_mul_right`: the
  Fourier transform of a dilation.
* `Real.fourier_comp_neg`, `Function.Even.fourier`, `Function.Odd.fourier`,
  `Function.Even.fourierInv_eq_fourier`: reflection and parity.
* `Real.fourier_eq_integral_cos_smul`: for even integrable `f`,
  `𝓕 f w = ∫ v, Real.cos (2 * π * ⟪v, w⟫) • f v`; `Real.fourier_ofReal_eq_integral_mul_cos` is the
  form for real-valued `f`, and `Real.fourier_real_eq_integral_cos_smul`,
  `Real.fourier_real_ofReal_eq_integral_mul_cos` are the forms on `ℝ`.
* `Real.fourier_fourier_smul_eq_integral`, `Real.fourier_mul_fourier_eq_integral`: the
  multiplication formula.
-/

public section

open MeasureTheory

open scoped FourierTransform RealInnerProductSpace Real

namespace Real

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Linearity -/

/-- The Fourier transform of the zero function is zero. -/
@[simp]
protected theorem fourier_zero : 𝓕 (0 : V → E) = 0 := by
  ext w
  simp [fourier_eq]

/-- The Fourier transform commutes with negation. -/
@[simp]
protected theorem fourier_neg (f : V → E) : 𝓕 (-f) = -𝓕 f := by
  ext w
  simp [fourier_eq, integral_neg]

/-- The Fourier transform commutes with negation, pointwise version. -/
theorem fourier_fun_neg (f : V → E) (w : V) : 𝓕 (fun v ↦ -f v) w = -𝓕 f w :=
  congrFun (Real.fourier_neg f) w

/-- The Fourier transform commutes with multiplication by a complex scalar. -/
@[simp]
theorem fourier_const_smul (c : ℂ) (f : V → E) : 𝓕 (c • f) = c • 𝓕 f :=
  VectorFourier.fourierIntegral_const_smul _ _ _ f c

/-- The Fourier transform commutes with multiplication by a constant. -/
theorem fourier_const_mul (c : ℂ) (f : V → ℂ) (w : V) :
    𝓕 (fun v ↦ c * f v) w = c * 𝓕 f w :=
  congrFun (fourier_const_smul c f) w

/-- The Fourier transform commutes with multiplication by a constant. -/
theorem fourier_mul_const (f : V → ℂ) (c : ℂ) (w : V) :
    𝓕 (fun v ↦ f v * c) w = 𝓕 f w * c := by
  rw [funext fun v ↦ mul_comm (f v) c, fourier_const_mul, mul_comm]

/-- The Fourier transform is additive on integrable functions. -/
protected theorem fourier_add {f g : V → E} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f + g) = 𝓕 f + 𝓕 g :=
  VectorFourier.fourierIntegral_add continuous_fourierChar continuous_inner hf hg

/-- The Fourier transform is additive on integrable functions, pointwise version. -/
theorem fourier_fun_add {f g : V → E} (hf : Integrable f) (hg : Integrable g) (w : V) :
    𝓕 (fun v ↦ f v + g v) w = 𝓕 f w + 𝓕 g w :=
  congrFun (Real.fourier_add hf hg) w

/-- The Fourier transform commutes with subtraction of integrable functions. -/
protected theorem fourier_sub {f g : V → E} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f - g) = 𝓕 f - 𝓕 g := by
  rw [sub_eq_add_neg, Real.fourier_add hf hg.neg, Real.fourier_neg, sub_eq_add_neg]

/-- The Fourier transform commutes with subtraction of integrable functions, pointwise
version. -/
theorem fourier_fun_sub {f g : V → E} (hf : Integrable f) (hg : Integrable g) (w : V) :
    𝓕 (fun v ↦ f v - g v) w = 𝓕 f w - 𝓕 g w :=
  congrFun (Real.fourier_sub hf hg) w

/-- The Fourier transform of a finite sum of integrable functions, pointwise version. -/
theorem fourier_fun_sum {ι : Type*} (s : Finset ι) {f : ι → V → E}
    (hf : ∀ i ∈ s, Integrable (f i)) (w : V) :
    𝓕 (fun v ↦ ∑ i ∈ s, f i v) w = ∑ i ∈ s, 𝓕 (f i) w := by
  simp only [fourier_eq, Finset.smul_sum]
  exact integral_finsetSum s fun i hi ↦ (fourierIntegral_convergent_iff w).2 (hf i hi)

/-- The Fourier transform of a finite sum of integrable functions. -/
protected theorem fourier_sum {ι : Type*} (s : Finset ι) {f : ι → V → E}
    (hf : ∀ i ∈ s, Integrable (f i)) : 𝓕 (∑ i ∈ s, f i) = ∑ i ∈ s, 𝓕 (f i) := by
  ext w
  rw [Finset.sum_apply, ← fourier_fun_sum s hf w, Finset.sum_fn]

/-! ### Dilation -/

/-- The Fourier transform of a dilation: for `c ≠ 0`,
`𝓕 (fun v ↦ f (c • v)) w = |(c ^ finrank ℝ V)⁻¹| • 𝓕 f (c⁻¹ • w)`. -/
theorem fourier_comp_smul (f : V → E) {c : ℝ} (hc : c ≠ 0) (w : V) :
    𝓕 (fun v ↦ f (c • v)) w = |(c ^ Module.finrank ℝ V)⁻¹| • 𝓕 f (c⁻¹ • w) := by
  simp only [fourier_eq]
  rw [← Measure.integral_comp_smul]
  congr 1 with v
  rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hc]

/-- The Fourier transform of a dilation on `ℝ`: for `a ≠ 0`,
`𝓕 (fun x ↦ f (a * x)) w = |a⁻¹| • 𝓕 f (w / a)`. -/
theorem fourier_comp_mul_left (f : ℝ → E) {a : ℝ} (ha : a ≠ 0) (w : ℝ) :
    𝓕 (fun x ↦ f (a * x)) w = |a⁻¹| • 𝓕 f (w / a) := by
  simpa [div_eq_inv_mul] using fourier_comp_smul f ha w

/-- The Fourier transform of a dilation on `ℝ`: for `a ≠ 0`,
`𝓕 (fun x ↦ f (x * a)) w = |a⁻¹| • 𝓕 f (w / a)`. -/
theorem fourier_comp_mul_right (f : ℝ → E) {a : ℝ} (ha : a ≠ 0) (w : ℝ) :
    𝓕 (fun x ↦ f (x * a)) w = |a⁻¹| • 𝓕 f (w / a) := by
  simpa only [mul_comm a] using fourier_comp_mul_left f ha w

/-! ### Reflection and parity -/

/-- The Fourier transform of `f ∘ neg` is `𝓕 f ∘ neg`. -/
theorem fourier_comp_neg (f : V → E) (w : V) : 𝓕 (fun v ↦ f (-v)) w = 𝓕 f (-w) := by
  rw [← fourierInv_eq_fourier_comp_neg, fourierInv_eq_fourier_neg]

/-- The Fourier transform of an even function is even. -/
theorem _root_.Function.Even.fourier {f : V → E} (hf : f.Even) : (𝓕 f).Even := fun w ↦ by
  rw [← fourier_comp_neg, funext hf]

/-- The Fourier transform of an odd function is odd. -/
theorem _root_.Function.Odd.fourier {f : V → E} (hf : f.Odd) : (𝓕 f).Odd := fun w ↦ by
  rw [← fourier_comp_neg, funext hf, fourier_fun_neg]

/-- For an even function, the inverse Fourier transform is the Fourier transform. -/
theorem _root_.Function.Even.fourierInv_eq_fourier {f : V → E} (hf : f.Even) : 𝓕⁻ f = 𝓕 f := by
  ext w
  rw [fourierInv_eq_fourier_neg, hf.fourier.eq w]

/-! ### The cosine form for even functions -/

/-- The Fourier transform of an even integrable function is its cosine transform:
`𝓕 f w = ∫ v, Real.cos (2 * π * ⟪v, w⟫) • f v`. -/
theorem fourier_eq_integral_cos_smul {f : V → E} (hf : f.Even) (hi : Integrable f) (w : V) :
    𝓕 f w = ∫ v, Real.cos (2 * π * ⟪v, w⟫) • f v := by
  have h2 : (2 : ℝ) • 𝓕 f w = (2 : ℝ) • ∫ v, Real.cos (2 * π * ⟪v, w⟫) • f v :=
    calc (2 : ℝ) • 𝓕 f w = 𝓕 f w + 𝓕 f (-w) := by rw [two_smul, hf.fourier.eq w]
    _ = ∫ v, (𝐞 (-⟪v, w⟫) • f v + 𝐞 (-⟪v, -w⟫) • f v) := by
      rw [fourier_eq, fourier_eq, integral_add ((fourierIntegral_convergent_iff w).2 hi)
        ((fourierIntegral_convergent_iff (-w)).2 hi)]
    _ = ∫ v, (2 : ℝ) • (Real.cos (2 * π * ⟪v, w⟫) • f v) := by
      congr 1 with v
      rw [inner_neg_right, neg_neg, Circle.smul_def, Circle.smul_def, ← add_smul, smul_smul,
        ← Complex.coe_smul]
      congr 1
      rw [fourierChar_apply, fourierChar_apply]
      push_cast
      rw [Complex.two_cos]
      ring_nf
    _ = (2 : ℝ) • ∫ v, Real.cos (2 * π * ⟪v, w⟫) • f v := integral_smul _ _
  rw [← inv_smul_smul₀ (two_ne_zero' ℝ) (𝓕 f w), h2, inv_smul_smul₀ (two_ne_zero' ℝ)]

/-- The Fourier transform of an even integrable function on `ℝ` is its cosine transform:
`𝓕 f w = ∫ v, Real.cos (2 * π * v * w) • f v`. -/
theorem fourier_real_eq_integral_cos_smul {f : ℝ → E} (hf : f.Even) (hi : Integrable f)
    (w : ℝ) : 𝓕 f w = ∫ v : ℝ, Real.cos (2 * π * v * w) • f v := by
  rw [fourier_eq_integral_cos_smul hf hi w]
  congr 1 with v
  rw [RCLike.inner_apply, conj_trivial, mul_comm w v, ← mul_assoc]

/-- The Fourier transform of an even integrable real function is real, and equals its cosine
transform: `𝓕 (fun v ↦ (f v : ℂ)) w = ∫ v, f v * Real.cos (2 * π * ⟪v, w⟫)`. -/
theorem fourier_ofReal_eq_integral_mul_cos {f : V → ℝ} (hf : f.Even) (hi : Integrable f)
    (w : V) :
    𝓕 (fun v ↦ (f v : ℂ)) w = ((∫ v, f v * Real.cos (2 * π * ⟪v, w⟫) : ℝ) : ℂ) := by
  have he : (fun v ↦ (f v : ℂ)).Even := fun v ↦ congrArg Complex.ofReal (hf v)
  rw [fourier_eq_integral_cos_smul he hi.ofReal w, ← integral_complex_ofReal]
  congr 1 with v
  rw [Complex.real_smul, Complex.ofReal_mul, mul_comm]

/-- The Fourier transform of an even integrable real function on `ℝ` is real, and equals its
cosine transform: `𝓕 (fun v ↦ (f v : ℂ)) w = ∫ v, f v * Real.cos (2 * π * v * w)`. -/
theorem fourier_real_ofReal_eq_integral_mul_cos {f : ℝ → ℝ} (hf : f.Even) (hi : Integrable f)
    (w : ℝ) :
    𝓕 (fun v ↦ (f v : ℂ)) w = ((∫ v : ℝ, f v * Real.cos (2 * π * v * w) : ℝ) : ℂ) := by
  rw [fourier_ofReal_eq_integral_mul_cos hf hi w]
  congr 3 with v
  rw [RCLike.inner_apply, conj_trivial, mul_comm w v, ← mul_assoc]

/-- The Fourier transform of an even integrable real function is real. -/
theorem _root_.Function.Even.fourier_ofReal_im {f : V → ℝ} (hf : f.Even) (hi : Integrable f)
    (w : V) : (𝓕 (fun v ↦ (f v : ℂ)) w).im = 0 := by
  rw [fourier_ofReal_eq_integral_mul_cos hf hi w, Complex.ofReal_im]

/-! ### The multiplication formula -/

/-- The multiplication formula: for integrable `f` and `k`, the Fourier transform of
`𝓕 k • f` is `w ↦ ∫ u, k u • 𝓕 f (w + u)`. -/
theorem fourier_fourier_smul_eq_integral {f : V → E} {k : V → ℂ} (hf : Integrable f)
    (hk : Integrable k) (w : V) :
    𝓕 (fun v ↦ 𝓕 k v • f v) w = ∫ u, k u • 𝓕 f (w + u) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [fourier_eq, integral_of_not_completeSpace hE]
  simp only [fourier_eq, Circle.smul_def]
  calc
    _ = ∫ v, ∫ u, k u • (𝐞 (-⟪v, w + u⟫) : ℂ) • f v := by
      congr 1 with v
      rw [← integral_smul_const, ← integral_smul]
      congr 1 with u
      rw [smul_eq_mul, smul_smul, smul_smul, inner_add_right, neg_add, AddChar.map_add_eq_mul,
        Circle.coe_mul, real_inner_comm v u]
      congr 1
      ring
    _ = ∫ u, ∫ v, k u • (𝐞 (-⟪v, w + u⟫) : ℂ) • f v := by
      refine integral_integral_swap ((hf.norm.mul_prod hk.norm).mono' ?_
        (.of_forall fun p ↦ ?_))
      · exact hk.1.comp_snd.smul
          ((Continuous.aestronglyMeasurable (by fun_prop)).smul hf.1.comp_fst)
      · simp [Function.uncurry_def, norm_smul, mul_comm]
    _ = _ := by simp_rw [integral_smul]

/-- The multiplication formula: for integrable `f` and `k`, the Fourier transform of
`f * 𝓕 k` is `w ↦ ∫ u, k u * 𝓕 f (w + u)`. -/
theorem fourier_mul_fourier_eq_integral {f k : V → ℂ} (hf : Integrable f) (hk : Integrable k)
    (w : V) : 𝓕 (fun v ↦ f v * 𝓕 k v) w = ∫ u, k u * 𝓕 f (w + u) := by
  simpa only [smul_eq_mul, mul_comm (f _)] using fourier_fourier_smul_eq_integral hf hk w

end Real
