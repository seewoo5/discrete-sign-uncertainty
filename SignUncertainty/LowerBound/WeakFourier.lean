import ForMathlib.Analysis.Fourier.FourierTransform
import SignUncertainty.Discrete.Poisson
import SignUncertainty.LowerBound.Staircase
/-!
# Fourier compatibility of the staircase in the weak sense

Definition 3.6, Lemmas 3.7 and 3.8, and Proposition 3.9 of the manuscript. For a fixed good
function `φ`, uniformly over normalized `s`-eigenfunctions `f`,
`⟨S_N f, φ̂⟩ - s ⟨S_N f, φ⟩ → 0` as `N → ∞`. The proof compares both pairings with
`N^{-1/2} ∑_{|m| ≤ q} f(m) (D_N ·)(m)`, where `D_N` is the discretization (3.2). It uses
Proposition 3.2 (the discrete Fourier transform of `D_N φ` is `D_N φ̂`) and the symmetry of the
discrete Fourier transform.
-/

open MeasureTheory Real Finset Filter Topology
open Informal
open scoped FourierTransform ContDiff

namespace SignUncertainty

variable {q : ℕ}

/-- The cosine transform `ĝ(ξ) = ∫ g(x) cos(2πxξ) dx`, the Fourier transform of an even `g`. -/
noncomputable def cosTransform (g : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ x, g x * Real.cos (2 * π * x * ξ)

/-- For an even integrable real `g`, `𝓕 g = cosTransform g`. -/
lemma fourierC_eq_cosTransform {g : ℝ → ℝ} (he : ∀ x, g (-x) = g x) (hi : Integrable g)
    (ξ : ℝ) : 𝓕 (fun x ↦ (g x : ℂ)) ξ = cosTransform g ξ :=
  Real.fourier_real_ofReal_eq_integral_mul_cos he hi ξ

set_option doc.verso true in
/-- *Definition 3.6*, for the pair $`(\phi, \psi)` with $`\psi = \hat\phi`. A good function
$`\phi` is real, even and continuous; $`\phi` and $`\psi` are $`O((1+x^2)^{-1})`, and both are
Lipschitz. The manuscript asks for integrability instead of continuity; each follows from the other
conditions. -/
@[blueprint "def:good" (autoDeps := true)]
structure GoodPair (φ ψ : ℝ → ℝ) : Prop extends PoissonPair φ ψ where
  /-- $`\phi` is Lipschitz. -/
  lipschitz_left : ∃ K, ∀ x y, |φ x - φ y| ≤ K * |x - y|
  /-- $`\psi = \hat\phi` is Lipschitz. -/
  lipschitz_right : ∃ K, ∀ x y, |ψ x - ψ y| ≤ K * |x - y|

/-- Decay and Lipschitz bounds for a complex Schwartz function on `ℝ`. -/
lemma schwartz_decay_lipschitz (F : SchwartzMap ℝ ℂ) :
    (∃ C, ∀ x, ‖F x‖ ≤ C / (1 + x ^ 2)) ∧ ∃ K, ∀ x y, ‖F x - F y‖ ≤ K * |x - y| := by
  refine ⟨⟨SchwartzMap.seminorm ℝ 0 0 F + SchwartzMap.seminorm ℝ 2 0 F, fun x ↦ ?_⟩,
    SchwartzMap.seminorm ℝ 0 1 F, fun x y ↦ ?_⟩
  · have h2 := SchwartzMap.le_seminorm' ℝ 2 0 F x
    simp only [sq_abs, iteratedDeriv_zero] at h2
    rw [le_div_iff₀ (by positivity)]
    linarith [SchwartzMap.norm_le_seminorm ℝ F x]
  · refine convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ F.differentiableAt)
      (fun z _ ↦ ?_) trivial trivial
    simpa using SchwartzMap.le_seminorm' ℝ 0 1 F z

set_option doc.verso true in
/-- *Lemma 3.7.* A compactly supported, smooth, real and even function $`\phi` is good. Lean writes
$`\hat\phi` as the cosine transform of $`\phi`. -/
@[blueprint "lem:schwartz-good" (autoDeps := true)]
theorem goodPair_of_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (he : ∀ x, φ (-x) = φ x) : GoodPair φ (cosTransform φ) := by
  have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  set G : SchwartzMap ℝ ℂ :=
    (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  have hG : ∀ x, G x = (φ x : ℂ) := fun _ ↦ rfl
  have hFG : ∀ ξ, 𝓕 G ξ = cosTransform φ ξ := fourierC_eq_cosTransform he hi
  obtain ⟨⟨C1, hC1⟩, K1, hK1⟩ := schwartz_decay_lipschitz G
  obtain ⟨⟨C2, hC2⟩, K2, hK2⟩ := schwartz_decay_lipschitz (𝓕 G)
  refine ⟨⟨he, hφ.continuous, ?_, fourierC_eq_cosTransform he hi, ⟨C1, fun x ↦ ?_⟩,
    ⟨C2, fun x ↦ ?_⟩⟩, ⟨K1, fun x y ↦ ?_⟩, ⟨K2, fun x y ↦ ?_⟩⟩
  · exact (Complex.continuous_re.comp (𝓕 G).continuous).congr fun ξ ↦ by simp [hFG]
  · simpa [hG] using hC1 x
  · simpa [hFG] using hC2 x
  · simpa [hG, ← Complex.ofReal_sub] using hK1 x y
  · simpa [hFG, ← Complex.ofReal_sub] using hK2 x y

set_option doc.verso true in
/-- *Lemma 3.8.* If $`\phi` is $`K`-Lipschitz, then
$$`\Bigl|\int_{\mathbb R}(S_N f)\phi - \frac{1}{\sqrt N}\sum_{|m| \le q} f(m)\,
\phi\Bigl(\frac{m}{\sqrt N}\Bigr)\Bigr| \le \frac{K}{4\sqrt N}\|S_N f\|_1.`
Lean proves it with $`K/(2\sqrt N)` in place of $`K/(4\sqrt N)`; only the order $`N^{-1/2}` is
used. -/
@[blueprint "lem:step-lipschitz-error" (autoDeps := true)]
lemma abs_integral_stair_mul_sub (f : ℤ → ℝ) {φ : ℝ → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hφ : Continuous φ) (hK : ∀ x y, |φ x - φ y| ≤ K * |x - y|) :
    |(∫ x, stair q f x * φ x) - mesh q * ∑ m ∈ residues q, f m * φ (m * mesh q)| ≤
      K * mesh q / 2 * (mesh q * ∑ m ∈ residues q, |f m|) := by
  rw [integral_stair_mul (q := q) f hφ, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  have hint : IntegrableOn φ (cell q n) := hφ.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cell q n)
    (f := fun x ↦ φ x - φ (n * mesh q)) (C := K * (mesh q / 2)) (by simp [volume_cell])
    fun x hx ↦ (hK x _).trans <| mul_le_mul_of_nonneg_left (mem_cell_iff.1 hx).le hK0
  rw [integral_sub hint (integrableOn_const (by simp [volume_cell])), setIntegral_const,
    Measure.real, volume_cell, ENNReal.toReal_ofReal (mesh_pos q).le, smul_eq_mul] at hb
  rw [mul_left_comm, ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (by ring)

/-- Replacing the samples `φ(m/√N)` by the discretization `D_N φ(m)` costs `O(C/N)`, by
Lemma 3.3. -/
lemma abs_sum_mul_sub_period (f : ℤ → ℝ) {φ : ℝ → ℝ} {C : ℝ} (hφ : Decay φ C) :
    |mesh q * ∑ m ∈ residues q, f m * φ (m * mesh q) -
        mesh q * ∑ m ∈ residues q, f m * period q φ m| ≤
      4 * C * zetaZ / (2 * q + 1) * (mesh q * ∑ m ∈ residues q, |f m|) := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (mesh_pos q), abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_period_sub_le hφ hn)
    (abs_nonneg _)) (mesh_pos q).le).trans_eq (by ring)

set_option doc.verso true in
/-- *Proposition 3.9*, in the form used later. For a good pair $`(\phi, \psi)`, $`\psi = \hat\phi`,
there are numbers $`E(q) \to 0` such that
$$`\Bigl|\int (S_N f)\psi - s\int (S_N f)\phi\Bigr| \le E(q)`
for every even $`f` with $`\hat f = sf`, $`sf(0) \le 0` and $`\|S_N f\|_1 = 1`. The manuscript
gives the explicit bound $`(A(C_1 + C_2)/N + (K_1 + K_2)/(4\sqrt N))\|S_N f\|_1`. -/
@[blueprint "prop:step-weak-approx-eigenvector" (autoDeps := true)]
theorem weak_fourier_error {s : ℝ} (hs : s = 1 ∨ s = -1) {φ ψ : ℝ → ℝ} (h : GoodPair φ ψ) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ (q : ℕ) (f : ℤ → ℝ), EigenNormalized s q f →
      |(∫ x, stair q f x * ψ x) - s * ∫ x, stair q f x * φ x| ≤ E q := by
  obtain ⟨C1, hC1⟩ := h.decay_left
  obtain ⟨C2, hC2⟩ := h.decay_right
  obtain ⟨K1, hK1⟩ := h.lipschitz_left
  obtain ⟨K2, hK2⟩ := h.lipschitz_right
  have hK1' : 0 ≤ K1 := by simpa using (abs_nonneg _).trans (hK1 1 0)
  have hK2' : 0 ≤ K2 := by simpa using (abs_nonneg _).trans (hK2 1 0)
  refine ⟨fun q ↦ (K1 + K2) * mesh q / 2 +
    (4 * C1 * zetaZ / (2 * q + 1) + 4 * C2 * zetaZ / (2 * q + 1)), ?_, fun q f hf ↦ ?_⟩
  · have h1 : Tendsto (fun q : ℕ ↦ 2 * (q : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    rw [show (0 : ℝ) = (K1 + K2) * 0 / 2 + (0 + 0) by ring]
    exact (((Real.tendsto_sqrt_atTop.comp h1).inv_tendsto_atTop.const_mul _).div_const 2).add
      ((tendsto_const_nhds.div_atTop h1).add (tendsto_const_nhds.div_atTop h1))
  have hB : ∑ n ∈ residues q, f n * period q ψ n = s * ∑ n ∈ residues q, f n * period q φ n := by
    simp_rw [← dft_period h.toPoissonPair q, sum_mul_dft, Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hf.eigen n hn]
  have e1 := abs_integral_stair_mul_sub (q := q) f hK2' h.continuous_right hK2
  have e2 := abs_integral_stair_mul_sub (q := q) f hK1' h.continuous_left hK1
  have a1 := abs_sum_mul_sub_period (q := q) f hC2
  have a2 := abs_sum_mul_sub_period (q := q) f hC1
  rw [hf.norm, mul_one, abs_le] at e1 e2 a1 a2
  rw [hB] at a1
  rcases hs with rfl | rfl <;> refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [e1.1, e1.2, e2.1, e2.2, a1.1, a1.2, a2.1, a2.2]

end SignUncertainty
