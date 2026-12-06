import SignUncertainty.Discrete.UniformMinus.Params
import ForMathlib.Algebra.Order.BigOperators.Ring.Finset
import ForMathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import ForMathlib.Analysis.SpecialFunctions.Trigonometric.Complex
/-!
# The quotient cosine polynomial `L` and its sampled values

(4.3) and Lemma 4.3 of the manuscript. On the quotient pair `(N₀, κ₀)` with
`t κ₀ ≡ -1 (mod N₀)`, `L(x) = ∏_{j=1}^{κ₀-1} (x - cos(2πtj/N₀)) / (1 - cos(2πtj/N₀))`, as in
(4.3). By the proof of Lemma 3.6 of Bachoc–Pêcher–Thiéry, the roots of `L` are the numbers
`cos(2π⌊jN₀/κ₀⌋/N₀)`, `1 ≤ j < κ₀`, so `L` is the polynomial `L₀` of (9) of Bachoc–Pêcher–Thiéry
for `(k, d) = (N₀, κ₀)`. The formalization does not need this identification: it follows their
proofs of (14), below, and of Lemma 3.7, in `Coefficients.lean`, which apply to the roots in the
form `cos(2πts/N₀)` directly.

* `cosPoly_cos_eq_zero` (Lemma 4.3(1)): `L(cos(2πtk/N₀)) = 0` for `1 ≤ |k| < κ₀`.
* `cosPoly_nonneg` (Lemma 4.3(2), first part): `L ≥ 0` at every vertex cosine `cos(2πs/N₀)`,
  which is (14) in the proof of Lemma 3.5 of Bachoc–Pêcher–Thiéry. The roots of `j` and `κ₀ - j`
  belong to the adjacent vertices `tj` and `tj + 1`, so no vertex cosine lies strictly between
  them; for even `κ₀` the unpaired root at `j = κ₀/2` is the least vertex cosine.
* `cosPoly_cos_pos` (Lemma 4.3(2), second part): `L(cos(2πtk/N₀)) > 0` for `κ₀ ≤ k` and
  `2k < N₀`, since the vertex cosines `cos(2πtk/N₀)`, `0 ≤ k ≤ (N₀-1)/2`, are distinct.

Reference: C. Bachoc, A. Pêcher, A. Thiéry, *On the theta number of powers of cycle graphs*,
Combinatorica 33 (2013), 297–317. Statement numbers are those of the published version;
arXiv:1103.0444v1 numbers the statements of §3 one lower from Definition 3.3 on.
-/

open Real Finset

namespace SignUncertainty.UniformMinus

set_option doc.verso true in
/-- *(4.3)* The polynomial of Bachoc–Pêcher–Thiéry for the pair $`(N_0, \kappa_0)`: with
$`\theta_j = -2\pi tj/N_0`,
$$`L(x) = \prod_{j=1}^{\kappa_0 - 1} \frac{x - \cos\theta_j}{1 - \cos\theta_j}.`
For $`\kappa_0 = 1` it is $`1`. The formalization writes $`\cos(2\pi tj/N_0)` for
$`\cos\theta_j`. -/
@[blueprint "eqn:BPT-Lpoly" (autoDeps := true)]
noncomputable def cosPoly (N₀ κ₀ : ℕ) (t : ℤ) (x : ℝ) : ℝ :=
  ∏ j ∈ Icc 1 (κ₀ - 1), (x - cos (2 * π * t * j / N₀)) / (1 - cos (2 * π * t * j / N₀))

variable {N₀ κ₀ : ℕ} {t : ℤ}

private lemma QuotParams.N₀_ne_zero (hp : QuotParams N₀ κ₀ t) : N₀ ≠ 0 :=
  Nat.ne_zero_of_lt hp.two_mul_lt

/-- The denominators are positive: `cos(2πtj/N₀) ≠ 1` for `1 ≤ j < κ₀`. -/
lemma QuotParams.one_sub_cos_pos (hp : QuotParams N₀ κ₀ t) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j < κ₀) : 0 < 1 - cos (2 * π * t * j / N₀) := by
  refine sub_pos.2 ((cos_le_one _).lt_of_ne fun h ↦ ?_)
  have := (cos_two_pi_div_eq_iff hp.N₀_ne_zero (t * j) 0).1 (by simpa [mul_assoc] using h)
  rw [sub_zero, add_zero, or_self] at this
  lia [Int.le_of_dvd (by lia) (hp.dvd_of_dvd_mul this), hp.two_mul_lt]

/-- Lemma 4.3(1): `L(cos(2πtk/N₀)) = 0` for `1 ≤ |k| < κ₀`. -/
lemma cosPoly_cos_eq_zero {k : ℤ} (hk : 1 ≤ |k|) (hk' : |k| < κ₀) :
    cosPoly N₀ κ₀ t (cos (2 * π * t * k / N₀)) = 0 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k <;> simp only [abs_neg, Nat.abs_cast] at hk hk' <;>
    exact prod_eq_zero (i := n) (mem_Icc.2 ⟨by lia, by lia⟩) (by simp [neg_div])

/-- Lemma 4.3(2), first part, which is (14) in the proof of Lemma 3.5 of Bachoc–Pêcher–Thiéry:
if `t κ₀ ≡ -1 (mod N₀)`, then `L(cos(2πs/N₀)) ≥ 0` for every integer `s`. -/
lemma cosPoly_nonneg (hinv : (N₀ : ℤ) ∣ t * κ₀ + 1) (s : ℤ) :
    0 ≤ cosPoly N₀ κ₀ t (cos (2 * π * s / N₀)) := by
  -- The root of index `κ₀ - j` is the vertex cosine adjacent to the root of index `j`:
  -- `cos(2πt(κ₀-j)/N₀) = cos(2π(tj+1)/N₀)`, by `t κ₀ ≡ -1`.
  have hroot (j : ℕ) (hj : j ≤ κ₀) :
      cos (2 * π * t * (κ₀ - j : ℕ) / N₀) = cos (2 * π * (t * j + 1 : ℤ) / N₀) := by
    obtain rfl | h0 := eq_or_ne N₀ 0
    · simp
    simpa [mul_assoc] using (cos_two_pi_div_eq_iff h0 (t * (κ₀ - j : ℕ)) (t * j + 1)).2
      (.inr (by convert hinv using 1; push_cast [Nat.cast_sub hj]; ring))
  rw [cosPoly, prod_div_distrib]
  refine div_nonneg (prod_nonneg_of_involution (κ₀ - ·) (by grind) (by grind) (fun j hj ↦ ?_)
    (fun j _ hfix ↦ ?_)) (prod_nonneg fun j _ ↦ sub_nonneg.2 (cos_le_one _))
  · rw [hroot j (by grind)]
    simpa [mul_assoc] using cos_sub_cos_mul_cos_sub_cos_add_one_nonneg N₀ s (t * j)
  · rw [show (κ₀ : ℤ) = 2 * j by lia, mul_left_comm] at hinv
    simpa [mul_assoc] using sub_nonneg.2 (cos_le_cos_of_dvd_two_mul_add_one hinv s)

/-- `L(cos(2πtk/N₀)) ≥ 0` for every integer `k`: the case `s = tk` of `cosPoly_nonneg`. -/
lemma cosPoly_cos_mul_nonneg (hinv : (N₀ : ℤ) ∣ t * κ₀ + 1) (k : ℤ) :
    0 ≤ cosPoly N₀ κ₀ t (cos (2 * π * t * k / N₀)) := by
  simpa [mul_assoc] using cosPoly_nonneg hinv (t * k)

/-- Lemma 4.3(2), second part: `L(cos(2πtk/N₀)) > 0` for `κ₀ ≤ k` and `2k < N₀`. -/
lemma cosPoly_cos_pos (hp : QuotParams N₀ κ₀ t) {k : ℤ} (hk : κ₀ ≤ k) (hk' : 2 * k < N₀) :
    0 < cosPoly N₀ κ₀ t (cos (2 * π * t * k / N₀)) := by
  -- No factor vanishes: `cos(2πtk/N₀) = cos(2πtj/N₀)` would force `k ≡ ±j (mod N₀)`.
  refine (cosPoly_cos_mul_nonneg hp.inv k).lt_of_ne' (prod_ne_zero_iff.2 fun j hj ↦ ?_)
  rw [mem_Icc] at hj
  refine div_ne_zero (sub_ne_zero.2 fun h ↦ ?_) (hp.one_sub_cos_pos hj.1 (by lia)).ne'
  have := (cos_two_pi_div_eq_iff hp.N₀_ne_zero (t * k) (t * j)).1 (by simpa [mul_assoc] using h)
  rw [← mul_sub, ← mul_add] at this
  obtain h | h := this.imp hp.dvd_of_dvd_mul hp.dvd_of_dvd_mul <;> lia [Int.le_of_dvd (by lia) h]

end SignUncertainty.UniformMinus
