import OptimalFunctions.SignUncertainty.Discrete.UniformMinus.CosinePoly
import OptimalFunctions.SignUncertainty.Discrete.UniformMinus.ClassLift
/-!
# The seed `b` of the uniform construction and its spatial properties

Manuscript (4.4) and the first half of the proof of Proposition 4.5. Put `r = (g-1)/2`,
`A = cos(π/N₀)`, `B = cos(π/N)` and, on the quotient,
`U(θ) = L(cos θ)(2 + 2B cos θ)`, `R(θ) = L(cos θ)(A - cos(θ + π/N₀))`.
The seed lifts them to three residue classes modulo `g`:
`b(n) = 1_{g ∣ n} U(Θ(n)) + 1_{g ∣ n-r} R(Θ(n-r)) + 1_{g ∣ -n-r} R(Θ(-n-r))`.

**One construction for both cases**, as in §4 of the manuscript. For `g = 1` the three classes
coincide, `r = 0` and `A = B`, and the sum is `b(n) = (2 + 2B) L(cos Θ(n))`, a positive multiple
of the coprime seed (manuscript, Remark 4.6). Every property below is proved summand by summand,
so the same statements cover `g = 1` and `g > 1`.

* `seed_neg`: `b` is even.
* `seed_nonneg`: `b ≥ 0`. On the central class both factors of `U` are nonnegative; on the
  translated class `θ + π/N₀` is an odd multiple of `π/N₀`, so `A - cos(θ + π/N₀) ≥ 0`.
* `seed_eq_zero`: `b(n) = 0` for `1 ≤ |n| < κ`. On the central class this is `0 < |k| < κ₀`;
  on the translated class `|r + gk| < κ` forces `-κ₀ ≤ k ≤ κ₀ - 1`, where `L` vanishes except at
  `k = 0, -κ₀`, and there the factor `A - cos(θ_k + π/N₀)` vanishes.
* `seed_endpoint_pos`: `b(q) ≥ R(θ_{(N₀-1)/2}) > 0`, since `q = r + g (N₀-1)/2`.
-/

open Real Finset

namespace Research.SignUncertainty.UniformMinus

/-- The central quotient weight `U(θ) = L(cos θ)(2 + 2 cos(π/N) cos θ)`, `N = 2q + 1`. -/
noncomputable def centralWeight (q N₀ κ₀ : ℕ) (t : ℤ) (θ : ℝ) : ℝ :=
  cosPoly N₀ κ₀ t (cos θ) * (2 + 2 * cos (π / (2 * q + 1)) * cos θ)

/-- The translated quotient weight `R(θ) = L(cos θ)(cos(π/N₀) - cos(θ + π/N₀))`. -/
noncomputable def shiftWeight (N₀ κ₀ : ℕ) (t : ℤ) (θ : ℝ) : ℝ :=
  cosPoly N₀ κ₀ t (cos θ) * (cos (π / N₀) - cos (θ + π / N₀))

/-- The central class `n ↦ 1_{g ∣ n} U(Θ(n))`. -/
noncomputable def central (q g N₀ κ₀ : ℕ) (t : ℤ) (n : ℤ) : ℝ :=
  comb g 0 n * centralWeight q N₀ κ₀ t (angle q t n)

/-- The translated class `n ↦ 1_{g ∣ n - r} R(Θ(n - r))`, `r = (g-1)/2`. -/
noncomputable def shifted (q g N₀ κ₀ : ℕ) (t : ℤ) (n : ℤ) : ℝ :=
  comb g (offset g) n * shiftWeight N₀ κ₀ t (angle q t (n - offset g))

set_option doc.verso true in
/-- *(4.4)* With $`N = 2q + 1`, $`r = (g - 1)/2`, $`\theta_k = -2\pi tk/N_0`,
$`A = \cos(\pi/N_0)`, $`B = \cos(\pi/N)`, $`U(\theta) = 2(1 + B\cos\theta)L(\cos\theta)` and
$`R(\theta) = (A - \cos(\theta + \pi/N_0))L(\cos\theta)`,
$$`b(n) = \mathbf 1_{g \mid n}\,U(\theta_{n/g}) + \mathbf 1_{g \mid n - r}\,R(\theta_{(n - r)/g}) +
\mathbf 1_{g \mid n + r}\,R(\theta_{-(n + r)/g}),`
and $`a = b + \hat b`. The formalization writes $`\theta_{s/g}` as $`-2\pi ts/N`. -/
@[blueprint "eqn:b-general" (autoDeps := true)]
noncomputable def seed (q g N₀ κ₀ : ℕ) (t : ℤ) (n : ℤ) : ℝ :=
  central q g N₀ κ₀ t n + shifted q g N₀ κ₀ t n + shifted q g N₀ κ₀ t (-n)

variable {q g N₀ κ₀ : ℕ} {t : ℤ}

/-! ### Evenness -/

lemma centralWeight_neg (θ : ℝ) : centralWeight q N₀ κ₀ t (-θ) = centralWeight q N₀ κ₀ t θ := by
  simp [centralWeight]

lemma central_neg (n : ℤ) : central q g N₀ κ₀ t (-n) = central q g N₀ κ₀ t n := by
  simp [central, comb_neg, angle_neg, centralWeight_neg]

lemma seed_neg (n : ℤ) : seed q g N₀ κ₀ t (-n) = seed q g N₀ κ₀ t n := by
  rw [seed, seed, central_neg, neg_neg, add_right_comm]

/-! ### The quotient weights at the sample angles `θ_k = -2πtk/N₀` -/

private lemma sample_add (t k : ℤ) (N₀ : ℕ) :
    -(2 * π * t * k / N₀) + π / N₀ = π * ((1 - 2 * t * k : ℤ) : ℝ) / N₀ := by
  push_cast; ring

private lemma odd_one_sub (t k : ℤ) : Odd (1 - 2 * t * k) := ⟨-(t * k), by ring⟩

lemma centralWeight_sample_nonneg (hinv : (N₀ : ℤ) ∣ t * κ₀ + 1) (k : ℤ) :
    0 ≤ centralWeight q N₀ κ₀ t (-(2 * π * t * k / N₀)) := by
  rw [centralWeight, cos_neg]
  refine mul_nonneg (cosPoly_cos_mul_nonneg hinv k) ?_
  nlinarith [neg_one_le_cos (π / (2 * q + 1)), cos_le_one (π / (2 * q + 1)),
    neg_one_le_cos (2 * π * t * k / N₀), cos_le_one (2 * π * t * k / N₀)]

lemma centralWeight_sample_eq_zero {k : ℤ} (hk : 1 ≤ |k|) (hk' : |k| < κ₀) :
    centralWeight q N₀ κ₀ t (-(2 * π * t * k / N₀)) = 0 := by
  rw [centralWeight, cos_neg, cosPoly_cos_eq_zero hk hk', zero_mul]

/-- `θ_k + π/N₀ = π(1 - 2tk)/N₀` is an odd multiple of `π/N₀`, so `R(θ_k) ≥ 0`. -/
lemma shiftWeight_sample_nonneg (hp : QuotParams N₀ κ₀ t) (k : ℤ) :
    0 ≤ shiftWeight N₀ κ₀ t (-(2 * π * t * k / N₀)) := by
  rw [shiftWeight, cos_neg, sample_add]
  exact mul_nonneg (cosPoly_cos_mul_nonneg hp.inv k)
    (sub_nonneg.2 (cos_odd_le (pos_of_gt hp.two_mul_lt) (odd_one_sub t k)))

/-- `R(θ_k) = 0` for `-κ₀ ≤ k ≤ κ₀ - 1`: `L` vanishes for `k ≠ 0, -κ₀`, and
`cos(θ_k + π/N₀) = cos(π/N₀)` at `k = 0` and, by `t κ₀ ≡ -1`, at `k = -κ₀`. -/
lemma shiftWeight_sample_eq_zero (hp : QuotParams N₀ κ₀ t) {k : ℤ} (hk : -(κ₀ : ℤ) ≤ k)
    (hk' : k < κ₀) : shiftWeight N₀ κ₀ t (-(2 * π * t * k / N₀)) = 0 := by
  rw [shiftWeight]
  obtain rfl | h0 := eq_or_ne k 0
  · simp
  obtain rfl | h1 := eq_or_ne k (-κ₀)
  · obtain ⟨m, hm⟩ := hp.inv
    have hN : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hp.two_mul_lt)
    refine mul_eq_zero_of_right _ (sub_eq_zero.2 (cos_eq_cos_iff.2 ⟨m, .inr ?_⟩))
    push_cast
    field_simp
    linear_combination 2 * (by exact_mod_cast hm : (t * κ₀ + 1 : ℝ) = N₀ * m)
  · rw [cos_neg, cosPoly_cos_eq_zero (Int.one_le_abs h0) (abs_lt.2 ⟨by lia, hk'⟩), zero_mul]

/-- `R(θ_{k_*}) > 0` at `k_* = (N₀-1)/2`: `L(cos θ_{k_*}) > 0` since `κ₀ ≤ k_*`, and the cosine
factor is positive since `k_* ≢ 0, -κ₀ (mod N₀)` (`Real.cos_pi_mul_div_lt_cos_pi_div`). -/
lemma shiftWeight_endpoint_pos (hp : QuotParams N₀ κ₀ t) :
    0 < shiftWeight N₀ κ₀ t (-(2 * π * t * ((N₀ - 1) / 2 : ℕ) / N₀)) := by
  have h1 := hp.one_le
  have h2 := hp.two_mul_lt
  set k : ℕ := (N₀ - 1) / 2
  rw [shiftWeight, cos_neg, ← Int.cast_natCast (R := ℝ) k, sample_add]
  refine mul_pos (cosPoly_cos_pos hp (by lia) (by lia))
    (sub_pos.2 (cos_pi_mul_div_lt_cos_pi_div (by lia) (odd_one_sub t k) ?_ ?_))
  · rw [sub_sub_cancel_left, dvd_neg, mul_assoc, mul_dvd_mul_iff_left two_ne_zero]
    exact fun h => by lia [Int.le_of_dvd (by lia) (hp.dvd_of_dvd_mul h)]
  · rw [show (1 - 2 * t * k + 1 : ℤ) = 2 * (t * κ₀ + 1 - t * (κ₀ + k)) by ring,
      mul_dvd_mul_iff_left two_ne_zero, dvd_sub_right hp.inv]
    exact fun h => by lia [Int.le_of_dvd (by lia) (hp.dvd_of_dvd_mul h)]

/-! ### Signs, zeros and the endpoint on the full cycle -/

lemma central_nonneg (hp : Params q g N₀ κ₀ t) (n : ℤ) : 0 ≤ central q g N₀ κ₀ t n := by
  obtain ⟨k, rfl⟩ | h := em ((g : ℤ) ∣ n)
  · rw [central, angle_mul hp.card_eq]
    exact mul_nonneg (comb_nonneg _ _ _) (centralWeight_sample_nonneg hp.inv k)
  · rw [central, comb_of_not_dvd (by simpa using h), zero_mul]

lemma shifted_nonneg (hp : Params q g N₀ κ₀ t) (n : ℤ) : 0 ≤ shifted q g N₀ κ₀ t n := by
  obtain ⟨k, hk⟩ | h := em ((g : ℤ) ∣ n - offset g)
  · rw [shifted, hk, angle_mul hp.card_eq]
    exact mul_nonneg (comb_nonneg _ _ _) (shiftWeight_sample_nonneg hp.quot k)
  · rw [shifted, comb_of_not_dvd h, zero_mul]

set_option doc.verso true in
/-- *Spatial signs*: $`b(n) \ge 0` for every $`n`. -/
lemma seed_nonneg (hp : Params q g N₀ κ₀ t) (n : ℤ) : 0 ≤ seed q g N₀ κ₀ t n :=
  add_nonneg (add_nonneg (central_nonneg hp n) (shifted_nonneg hp n)) (shifted_nonneg hp (-n))

/-- The central class vanishes on the gap: `g ∣ n`, `0 < |n| < g κ₀` gives `0 < |n/g| < κ₀`. -/
lemma central_eq_zero (hp : Params q g N₀ κ₀ t) {n : ℤ} (hn : 1 ≤ |n|)
    (hn' : |n| < (g * κ₀ : ℕ)) : central q g N₀ κ₀ t n = 0 := by
  refine comb_mul_eq_zero fun ⟨k, hk⟩ => ?_
  obtain rfl := (sub_zero n).symm.trans hk
  have hg : (0 : ℤ) < g := mod_cast Nat.pos_of_mul_pos_right (two_pos.trans_le hp.two_le)
  rw [abs_mul, abs_of_pos hg, Nat.cast_mul] at hn'
  rw [angle_mul hp.card_eq]
  exact centralWeight_sample_eq_zero (Int.one_le_abs (by rintro rfl; simp at hn))
    (lt_of_mul_lt_mul_left hn' hg.le)

/-- The translated class vanishes for `|n| < κ` (including `n = 0`): `n = r + gk` with
`|n| < g κ₀` and `0 ≤ r < g` gives `-κ₀ ≤ k ≤ κ₀ - 1`. -/
lemma shifted_eq_zero (hp : Params q g N₀ κ₀ t) {n : ℤ} (hn : |n| < (g * κ₀ : ℕ)) :
    shifted q g N₀ κ₀ t n = 0 := by
  refine comb_mul_eq_zero fun ⟨k, hk⟩ => ?_
  have hg : (0 : ℤ) < g := mod_cast Nat.pos_of_mul_pos_right (two_pos.trans_le hp.two_le)
  have hr : (offset g : ℤ) < g := by unfold offset; lia
  rw [Nat.cast_mul, abs_lt] at hn
  rw [hk, angle_mul hp.card_eq]
  exact shiftWeight_sample_eq_zero hp.quot (by nlinarith) (by nlinarith)

set_option doc.verso true in
/-- *Spatial zeros*: $`b(n) = 0` for $`1 \le |n| < \kappa`, where $`\kappa = g\kappa_0`. -/
lemma seed_eq_zero (hp : Params q g N₀ κ₀ t) {n : ℤ} (hn : 1 ≤ |n|)
    (hn' : |n| < (g * κ₀ : ℕ)) : seed q g N₀ κ₀ t n = 0 := by
  rw [seed, central_eq_zero hp hn hn', shifted_eq_zero hp hn',
    shifted_eq_zero hp (by rwa [abs_neg]), add_zero, add_zero]

/-- The endpoint `q = r + g (N₀-1)/2` lies on the translated class, where `R > 0`. -/
lemma shifted_endpoint_pos (hp : Params q g N₀ κ₀ t) : 0 < shifted q g N₀ κ₀ t q := by
  have hq : (q : ℤ) - offset g = g * (((N₀ - 1) / 2 : ℕ) : ℤ) := by lia [hp.q_eq]
  rw [shifted, comb_of_dvd ⟨_, hq⟩, hq, angle_mul hp.card_eq, one_mul]
  exact_mod_cast shiftWeight_endpoint_pos hp.quot

set_option doc.verso true in
/-- *The endpoint*: $`b(q) > 0`. -/
lemma seed_endpoint_pos (hp : Params q g N₀ κ₀ t) : 0 < seed q g N₀ κ₀ t q :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (central_nonneg hp q) (shifted_endpoint_pos hp))
    (shifted_nonneg hp (-q))

end Research.SignUncertainty.UniformMinus
