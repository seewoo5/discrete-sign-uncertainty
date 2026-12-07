import SignUncertainty.LowerBound.Compactness
import SignUncertainty.NegativeSign.MinusLower
import SignUncertainty.NegativeSign.MinusStrict
import SignUncertainty.NegativeSign.Triangle
import SignUncertainty.NegativeSign.Uniqueness
/-!
# The value `A₋(1) = 1`

The value `A₋(1) = 1` is stated in §1.1 of Gonçalves–Oliveira e Silva–Ramos 2023
(F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos, *New sign uncertainty principles*, Discrete
Analysis 2023, arXiv:2003.10771v4), and the manuscript cites the lower bound from there.

* `A₋(1) ≤ 1`: the extremal function `sinc²(x) - (1 - |x|)₊` named in §1.1 of
  Gonçalves–Oliveira e Silva–Ramos 2023 is an admissible `-1`-eigenfunction that is nonnegative
  on `|x| ≥ 1`.
* `A₋(1) ≥ 1`: if `r(f) r(-f̂) < 1`, the smoothed Poisson argument (`MinusLower.lean`) makes
  `f` and `f̂` vanish near infinity, and then `f = 0` (`Uniqueness.lean`).

Neither half uses the discrete tent bound. With the value in hand, the extremal function also
gives the functions of Proposition 2.4 of the manuscript for `s = -1` at every radius
`R > A₋(1)` (`MinusStrict.lean`).
-/

open MeasureTheory Real Filter
open Informal
open scoped FourierTransform

namespace SignUncertainty

/-- The extremal function `g = Ĝ - G` of `A₋(1)`, with `G(x) = max{1 - |x|, 0}` and
`Ĝ(x) = (sin πx/πx)²` (§1.1 of Gonçalves–Oliveira e Silva–Ramos 2023). -/
noncomputable def minusExtremal (x : ℝ) : ℝ := sincSq x - tri x

lemma continuous_minusExtremal : Continuous minusExtremal :=
  continuous_sincSq.sub continuous_tri

lemma minusExtremal_neg (x : ℝ) : minusExtremal (-x) = minusExtremal x := by
  simp [minusExtremal, sincSq_neg, tri_neg]

lemma integrable_minusExtremal : Integrable minusExtremal :=
  integrable_sincSq.sub integrable_tri

lemma minusExtremal_zero : minusExtremal 0 = 0 := by
  simp [minusExtremal, sincSq_zero, tri_zero]

lemma minusExtremal_eq {x : ℝ} (hx : 1 ≤ |x|) : minusExtremal x = sincSq x := by
  rw [minusExtremal, tri_eq_zero hx, sub_zero]

lemma minusExtremal_nonneg {x : ℝ} (hx : 1 ≤ |x|) : 0 ≤ minusExtremal x :=
  minusExtremal_eq hx ▸ sincSq_nonneg x

lemma integrable_mul_cos {g : ℝ → ℝ} (hg : Integrable g) (ξ : ℝ) :
    Integrable fun x ↦ g x * Real.cos (2 * π * x * ξ) :=
  hg.mul_bdd (by fun_prop) (.of_forall fun _ ↦ Real.abs_cos_le_one _)

lemma cosTransform_minusExtremal (ξ : ℝ) : cosTransform minusExtremal ξ = -minusExtremal ξ := by
  have htri : cosTransform tri ξ = sincSq ξ :=
    mod_cast (fourierC_eq_cosTransform tri_neg integrable_tri ξ).symm.trans (fourierC_tri ξ)
  have hsinc : cosTransform sincSq ξ = tri ξ := mod_cast
    (fourierC_eq_cosTransform sincSq_neg integrable_sincSq ξ).symm.trans (fourierC_sincSq ξ)
  rw [minusExtremal, neg_sub, ← hsinc, ← htri]
  simpa only [cosTransform, minusExtremal, sub_mul] using
    integral_sub (integrable_mul_cos integrable_sincSq ξ) (integrable_mul_cos integrable_tri ξ)

lemma fourierC_minusExtremal (ξ : ℝ) :
    𝓕 (fun x ↦ (minusExtremal x : ℂ)) ξ = ((-1 : ℝ) : ℂ) * minusExtremal ξ := by
  simp [fourierC_eq_cosTransform minusExtremal_neg integrable_minusExtremal,
    cosTransform_minusExtremal]

lemma fourierRe_minusExtremal (ξ : ℝ) : fourierRe minusExtremal ξ = -minusExtremal ξ := by
  simp [fourierRe, fourierC_minusExtremal]

set_option doc.verso true in
/-- The function $`g(x) = (\sin \pi x/\pi x)^2 - \max(1 - |x|, 0)` of the proof of
Proposition 2.4 of the manuscript lies in $`\mathscr A_-(1)`. -/
@[blueprint "prop:strict-sup.extremal" (autoDeps := true)]
theorem admissible_minusExtremal : Admissible (-1) minusExtremal where
  ne_zero := Function.ne_iff.2 ⟨3 / 2, by
    rw [minusExtremal_eq (show 1 ≤ |(3 / 2 : ℝ)| by norm_num)]
    exact (sincSq_pos fun n hn ↦ absurd (by rify; linarith : (3 : ℤ) = 2 * n) (by lia)).ne'⟩
  continuous := continuous_minusExtremal
  even := minusExtremal_neg
  integrable := integrable_minusExtremal
  integrable_fourier := integrable_minusExtremal.neg.congr
    (.of_forall fun ξ ↦ (fourierRe_minusExtremal ξ).symm)
  eventuallyNonneg := ⟨1, fun _ ↦ minusExtremal_nonneg⟩
  eventuallyNonneg_fourier := ⟨1, fun ξ hξ ↦ by
    simpa [fourierRe_minusExtremal] using minusExtremal_nonneg hξ⟩
  fourier_zero_nonpos := by simp [fourierRe_minusExtremal, minusExtremal_zero]
  origin := by simp [minusExtremal_zero]

set_option doc.verso true in
/-- The upper bound in the value $`\mathrm A_-(1) = 1` of §1.1 of
Gonçalves–Oliveira e Silva–Ramos 2023: $`\mathrm A_-(1) \le 1`, from the function
$`g = \hat G - G`, $`G(x) = \max\{1 - |x|, 0\}`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2023.minus-value.upper" (autoDeps := true)]
theorem signConst_neg_le_one : signConst (-1) ≤ 1 :=
  signConst_le_of_eigenfunction (Or.inr rfl) admissible_minusExtremal fourierC_minusExtremal
    fun _ ↦ minusExtremal_nonneg

/-- The triangle is a kernel for the smoothed Poisson argument. -/
lemma goodKernel_tri : GoodKernel tri sincSq where
  continuous := continuous_tri
  even := tri_neg
  nonneg := tri_nonneg
  support := fun _ ↦ tri_eq_zero
  integral := integral_tri
  fourier := fourierC_tri
  fourier_nonneg := sincSq_nonneg
  fourier_continuous := continuous_sincSq
  fourier_decay := ⟨2, decay_sincSq⟩

set_option doc.verso true in
/-- The bound $`1 \le \mathrm A_-(1)` that the proof of Proposition 2.4 of the manuscript cites
from §1.1 of Gonçalves–Oliveira e Silva–Ramos 2023: every $`f \in \mathscr A_-(1)` has
$`r(f)\,r(-\hat f) \ge 1`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2023.minus-lower" (autoDeps := true)]
theorem one_le_signConst_neg : 1 ≤ signConst (-1) := by
  refine le_csInf ⟨_, _, admissible_minusExtremal, rfl⟩ (Set.forall_mem_image.2 fun f hf ↦
    Real.one_le_sqrt.2 (not_lt.1 fun hlt ↦ ?_))
  obtain ⟨X, hX, hXF⟩ := compact_support_of_mul_lt_one goodKernel_tri hf hlt
  exact hf.ne_zero (funext fun x ↦ eq_zero_of_compact_support_fourier hf.continuous hX hXF x)

set_option doc.verso true in
/-- $`\mathrm A_-(1) = 1`, stated in §1.1 of Gonçalves–Oliveira e Silva–Ramos 2023. The manuscript
uses only the lower bound. -/
@[blueprint "cite:GoncalvesOliveiraRamos2023.minus-value" (autoDeps := true)]
theorem signConst_neg_one : signConst (-1) = 1 :=
  le_antisymm signConst_neg_le_one one_le_signConst_neg

set_option doc.verso true in
/-- The case $`s = -1` of Proposition 2.4 of the manuscript: every $`R > \mathrm A_-(1)` satisfies
$`R > 1`, and the averaging step applies to the function
$`g = \hat G - G`, $`G(x) = \max\{1 - |x|, 0\}`. -/
@[blueprint "prop:strict-sup.minus" (autoDeps := true)]
theorem strictApprox_minus : StrictApprox (-1) := fun _ hR ↦ by
  have hd : Decay minusExtremal 4 := fun x ↦
    (abs_sub _ _).trans <| (add_le_add (decay_sincSq x) (decay_tri x)).trans_eq <| by ring
  -- `g(x) = sinc²(x) - (1 - x) > 0` for `0 < x ≤ 1/10`
  have hnear (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1 / 10) : 0 < minusExtremal x := by
    rw [minusExtremal, tri_eq (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_pos h0]
    nlinarith [sincSq_gt h0 h1, sq_nonneg x, pow_lt_pow_left₀ pi_lt_four pi_pos.le two_ne_zero]
  exact exists_strict_of_extremal continuous_minusExtremal minusExtremal_neg hd
    cosTransform_minusExtremal minusExtremal_zero (fun _ ↦ minusExtremal_nonneg) hnear
    (one_le_signConst_neg.trans_lt hR)

end SignUncertainty
