import OptimalFunctions.SignUncertainty.Discrete.UniformMinus.CosinePoly
import ForMathlib.Algebra.Polynomial.QPochhammer
/-!
# The exponential coefficients `μ_m` of the quotient cosine polynomial

Lemma 4.3(3) of the manuscript, which cites Bachoc–Pêcher–Thiéry, arXiv:1103.0444v1, (11) and
Lemma 3.6; the argument here replaces that citation. With `ζ = e^{-2πit/N₀}` and
`Q(z) = ∏_{j=1}^{κ₀-1} (1 - ζ^j z) = ∑_{a<κ₀} γ_a z^a`, the factorization
`2 e^{iθ} (cos θ - cos φ) = (1 - e^{iφ} e^{iθ}) (1 - e^{-iφ} e^{iθ})` gives
`P(1) L(cos θ) = e^{-i(κ₀-1)θ} Q(e^{iθ}) Q̄(e^{iθ}) = ∑_m (∑_{a+b=m+κ₀-1} γ_a conj γ_b) e^{imθ}`,
where `P(1) = 2^{κ₀-1} ∏ (1 - cos(2πtj/N₀)) > 0` (`scale`). Hence `L(cos θ) = ∑ μ_m e^{imθ}`.

The functional equation `(1 - ζz) Q(ζz) = (1 - ζ^{κ₀} z) Q(z)` gives
`γ_m / γ_{m-1} = (ζ^{κ₀} - ζ^m)/(1 - ζ^m) = e^{iπ/N₀} sin(π(ρ_m - 1)/N₀) / sin(πρ_m/N₀)` with
`ρ_m = (-tm mod N₀) ∈ {2, …, N₀-1}`, so `γ_a = e^{iπa/N₀} c_a` with `c_a ≥ 0`. Then
`Re(γ_a conj γ_b) = c_a c_b cos(π(a-b)/N₀) ≥ 0` because `|a - b| < κ₀ < N₀/2`, so `μ_m ≥ 0`.
Only `μ_m ≥ 0` is needed, as in Lemma 4.3(3); the strict positivity `μ_m > 0` for `|m| < κ₀`
is not used.
-/

open Real Finset
open scoped ComplexConjugate

namespace Research.SignUncertainty.UniformMinus

/-- `ζ = e^{-2πit/N₀}`. -/
noncomputable def zeta (N₀ : ℕ) (t : ℤ) : ℂ :=
  Complex.exp (-(2 * π * t / N₀ : ℝ) * Complex.I)

/-- `Q(z) = ∏_{j=1}^{κ₀-1} (1 - ζ^j z)`. -/
noncomputable def qPoly (N₀ κ₀ : ℕ) (t : ℤ) : Polynomial ℂ :=
  Polynomial.qPochhammer (zeta N₀ t) (κ₀ - 1)

/-- The coefficients `γ_a` of `Q`. -/
noncomputable def gamma (N₀ κ₀ : ℕ) (t : ℤ) (a : ℕ) : ℂ :=
  (qPoly N₀ κ₀ t).coeff a

/-- The normalization `P(1) = 2^{κ₀-1} ∏_{j=1}^{κ₀-1} (1 - cos(2πtj/N₀))`. -/
noncomputable def scale (N₀ κ₀ : ℕ) (t : ℤ) : ℝ :=
  2 ^ (κ₀ - 1) * ∏ j ∈ Icc 1 (κ₀ - 1), (1 - cos (2 * π * t * j / N₀))

/-- The coefficient `∑_{a+b=m+κ₀-1} γ_a conj γ_b` of `e^{imθ}` in `P(1) L(cos θ)`. -/
noncomputable def conv (N₀ κ₀ : ℕ) (t : ℤ) (m : ℤ) : ℂ :=
  ∑ a ∈ range κ₀, ∑ b ∈ range κ₀,
    if (a : ℤ) + b = m + (κ₀ - 1) then gamma N₀ κ₀ t a * conj (gamma N₀ κ₀ t b) else 0

/-- The signed exponential coefficients `μ_m` of `L(cos θ) = ∑_m μ_m e^{imθ}`; they vanish for
`|m| ≥ κ₀`. -/
noncomputable def mu (N₀ κ₀ : ℕ) (t : ℤ) (m : ℤ) : ℝ :=
  (conv N₀ κ₀ t m).re / scale N₀ κ₀ t

/-- `ρ_l = (-t l mod N₀)`, the vertex with `ζ^l = e^{2πiρ_l/N₀}`. -/
def rho (N₀ : ℕ) (t : ℤ) (l : ℕ) : ℤ :=
  -(t * l) % N₀

/-- The modulus `c_m = ∏_{l=1}^{m} sin(π(ρ_l - 1)/N₀) / sin(πρ_l/N₀)` of `γ_m`. -/
noncomputable def gammaNorm (N₀ : ℕ) (t : ℤ) (m : ℕ) : ℝ :=
  ∏ l ∈ Icc 1 m, sin (π * (rho N₀ t l - 1) / N₀) / sin (π * rho N₀ t l / N₀)

variable {N₀ κ₀ : ℕ} {t : ℤ}

private lemma zeta_pow_eq (n : ℕ) :
    zeta N₀ t ^ n = Complex.exp (-(2 * π * t * n / N₀ : ℝ) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]; push_cast; ring_nf

/-! ### The expansion `L(cos θ) = ∑ μ_m e^{imθ}` -/

lemma scale_pos (hp : QuotParams N₀ κ₀ t) : 0 < scale N₀ κ₀ t :=
  mul_pos (by positivity) (prod_pos fun j hj => hp.one_sub_cos_pos (mem_Icc.1 hj).1
    (Nat.lt_of_le_sub_one hp.one_le (mem_Icc.1 hj).2))

/-- `Q(e^{iθ}) Q̄(e^{iθ}) = (2e^{iθ})^{κ₀-1} ∏_{j=1}^{κ₀-1} (cos θ - cos(2πtj/N₀))`, where `Q̄` has
the conjugate coefficients. -/
lemma eval_qPoly_mul_eval_conj (θ : ℝ) :
    (qPoly N₀ κ₀ t).eval (Complex.exp (θ * Complex.I)) *
        ((qPoly N₀ κ₀ t).map (starRingEnd ℂ)).eval (Complex.exp (θ * Complex.I)) =
      (2 * Complex.exp (θ * Complex.I)) ^ (κ₀ - 1) *
        ∏ j ∈ Icc 1 (κ₀ - 1), ((cos θ - cos (2 * π * t * j / N₀) : ℝ) : ℂ) := by
  rw [qPoly, Polynomial.map_qPochhammer, Polynomial.eval_qPochhammer,
    Polynomial.eval_qPochhammer, ← prod_mul_distrib, ← Ico_add_one_right_eq_Icc,
    prod_Ico_eq_prod_range, Nat.add_sub_cancel, pow_eq_prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Complex.two_mul_exp_mul_cos_sub_cos, ← map_pow, zeta_pow_eq, ← Complex.exp_conj, map_mul,
    map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul_neg, add_comm j 1, mul_comm]

lemma eval_qPoly_eq_sum (hκ₀ : 1 ≤ κ₀) (z : ℂ) :
    (qPoly N₀ κ₀ t).eval z = ∑ a ∈ range κ₀, gamma N₀ κ₀ t a * z ^ a :=
  Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_qPochhammer_le _ _).trans_lt (by lia)) z

lemma eval_map_conj_qPoly_eq_sum (hκ₀ : 1 ≤ κ₀) (z : ℂ) :
    ((qPoly N₀ κ₀ t).map (starRingEnd ℂ)).eval z =
      ∑ b ∈ range κ₀, conj (gamma N₀ κ₀ t b) * z ^ b := by
  simpa [gamma, qPoly] using Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt
    ((Polynomial.natDegree_qPochhammer_le _ _).trans_lt (by lia))) z

/-- `conv` is real: swapping `a` and `b` conjugates each term. -/
lemma conj_conv (m : ℤ) : conj (conv N₀ κ₀ t m) = conv N₀ κ₀ t m := by
  simp only [conv, map_sum, apply_ite conj, map_mul, Complex.conj_conj, map_zero]
  rw [sum_comm]
  simp only [add_comm, mul_comm]

/-- `P(1) L(cos θ) = ∑_{|m| ≤ κ₀} conv_m e^{imθ}`. -/
lemma scale_mul_cosPoly_cos (hp : QuotParams N₀ κ₀ t) (θ : ℝ) :
    ((scale N₀ κ₀ t * cosPoly N₀ κ₀ t (cos θ) : ℝ) : ℂ) =
      ∑ m ∈ Icc (-(κ₀ : ℤ)) κ₀, conv N₀ κ₀ t m * Complex.exp (m * θ * Complex.I) := by
  refine (mul_left_cancel₀ (pow_ne_zero (κ₀ - 1) (Complex.exp_ne_zero (θ * Complex.I))) ?_).symm
  simp only [conv, sum_mul, mul_sum]
  rw [scale, cosPoly, prod_div_distrib, mul_assoc,
    mul_div_cancel₀ _ (right_ne_zero_of_mul (scale_pos hp).ne'), Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_prod, Complex.ofReal_ofNat, mul_left_comm, ← mul_assoc,
    ← mul_pow, ← eval_qPoly_mul_eval_conj, eval_qPoly_eq_sum hp.one_le,
    eval_map_conj_qPoly_eq_sum hp.one_le, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun a ha => sum_comm.trans <| sum_congr rfl fun b hb => ?_
  rw [sum_eq_single_of_mem ((a : ℤ) + b - (κ₀ - 1)) (by grind)
    fun m _ hm => by rw [ite_eq_right (by lia), zero_mul, mul_zero], ite_eq_left (by ring)]
  simp only [← Complex.exp_nat_mul]
  rw [mul_left_comm, ← Complex.exp_add, mul_mul_mul_comm, ← Complex.exp_add]
  push_cast [Nat.cast_sub hp.one_le]
  ring_nf

set_option doc.verso true in
/-- *The exponential expansion* $`L(\cos\theta) = \sum_{|m| \le \kappa_0} \mu_m e^{im\theta}` with
real coefficients $`\mu_m`, where $`\mu_{\pm\kappa_0} = 0` (Lemma 4.3(3) of the manuscript). -/
lemma cosPoly_cos_eq_sum (hp : QuotParams N₀ κ₀ t) (θ : ℝ) :
    (cosPoly N₀ κ₀ t (cos θ) : ℂ) =
      ∑ m ∈ Icc (-(κ₀ : ℤ)) κ₀, (mu N₀ κ₀ t m : ℂ) * Complex.exp (m * θ * Complex.I) := by
  simp only [mu, Complex.ofReal_div, Complex.conj_eq_iff_re.1 (conj_conv _), div_mul_eq_mul_div,
    ← sum_div, ← scale_mul_cosPoly_cos hp, Complex.ofReal_mul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (scale_pos hp).ne')]

/-- `μ_m = 0` for `|m| ≥ κ₀`: no `a, b < κ₀` have `a + b = m + κ₀ - 1`. -/
lemma mu_eq_zero {m : ℤ} (hm : (κ₀ : ℤ) ≤ |m|) : mu N₀ κ₀ t m = 0 := by
  rw [mu, conv, sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right (by grind [le_abs']),
    Complex.zero_re, zero_div]

/-! ### The phases of `γ_a` and the sign of `μ_m` -/

lemma gamma_zero : gamma N₀ κ₀ t 0 = 1 :=
  Polynomial.coeff_qPochhammer_zero _ _

lemma gamma_eq_zero (hκ₀ : 1 ≤ κ₀) {a : ℕ} (ha : κ₀ ≤ a) : gamma N₀ κ₀ t a = 0 :=
  Polynomial.coeff_qPochhammer_eq_zero _ (by lia)

/-- The recurrence `(ζ^{m+1} - 1) γ_{m+1} = (ζ^{m+1} - ζ^{κ₀}) γ_m`. -/
lemma gamma_succ (hκ₀ : 1 ≤ κ₀) (m : ℕ) :
    (zeta N₀ t ^ (m + 1) - 1) * gamma N₀ κ₀ t (m + 1) =
      (zeta N₀ t ^ (m + 1) - zeta N₀ t ^ κ₀) * gamma N₀ κ₀ t m :=
  Nat.sub_add_cancel hκ₀ ▸ Polynomial.coeff_qPochhammer_succ (zeta N₀ t) (κ₀ - 1) m

/-- `ρ_m ∈ {2, …, N₀ - 1}` for `1 ≤ m < κ₀`: `ρ_m = 0` would give `m ≡ 0` and `ρ_m = 1` would
give `m ≡ κ₀ (mod N₀)`. -/
lemma rho_mem (hp : QuotParams N₀ κ₀ t) {m : ℕ} (hm : 1 ≤ m) (hm' : m < κ₀) :
    2 ≤ rho N₀ t m ∧ rho N₀ t m < N₀ := by
  have hN := hp.two_mul_lt
  have hd : (N₀ : ℤ) ∣ -(t * m) - rho N₀ t m := Int.dvd_self_sub_emod
  have h0 : 0 ≤ rho N₀ t m := Int.emod_nonneg _ (by lia)
  refine ⟨?_, Int.emod_lt_of_pos _ (by lia)⟩
  by_contra hcon
  interval_cases hρ : rho N₀ t m
  · lia [Int.le_of_dvd (by lia) (hp.dvd_of_dvd_mul (k := m) (by simpa using hd))]
  · lia [Int.le_of_dvd (by lia) (hp.dvd_of_dvd_mul (k := κ₀ - m)
      (by convert dvd_add hp.inv hd using 1; ring))]

lemma zeta_pow (hN₀ : 0 < N₀) (m : ℕ) :
    zeta N₀ t ^ m = Complex.exp ((2 * π * rho N₀ t m / N₀ : ℝ) * Complex.I) := by
  rw [zeta_pow_eq, Complex.exp_eq_exp_iff_exists_int, rho, Int.emod_def]
  exact ⟨-(t * m) / N₀, by push_cast; field_simp [hN₀.ne']; ring⟩

lemma zeta_pow_kappa (hp : QuotParams N₀ κ₀ t) :
    zeta N₀ t ^ κ₀ = Complex.exp ((2 * π / N₀ : ℝ) * Complex.I) := by
  have hρ : rho N₀ t κ₀ = 1 := (Int.emod_eq_iff (by lia [hp.two_mul_lt])).2
    ⟨by lia, by lia [hp.one_le, hp.two_mul_lt], by rw [sub_neg_eq_add, add_comm]; exact hp.inv⟩
  rw [zeta_pow (by lia [hp.two_mul_lt]), hρ]
  simp

lemma zeta_pow_ne_one (hp : QuotParams N₀ κ₀ t) {m : ℕ} (hm : 1 ≤ m) (hm' : m < κ₀) :
    zeta N₀ t ^ m ≠ 1 := fun h => (hp.one_sub_cos_pos hm hm').ne' <| sub_eq_zero.2 <| by
  simpa [zeta_pow_eq, Complex.exp_re] using (congrArg Complex.re h).symm

private lemma exp_sub_exp_mul_sin {a b x y z : ℝ} (hx : x = 2 * a) (hy : y = 2 * b)
    (hz : z = b - a) :
    (Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)) * Complex.sin b =
      Complex.exp (a * Complex.I) * Complex.sin z * (1 - Complex.exp (y * Complex.I)) := by
  subst hx hy hz
  have e (w : ℝ) : Complex.exp ((2 * w : ℝ) * Complex.I) = Complex.exp (w * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  simp only [e, Complex.sin, Complex.ofReal_sub, neg_mul, Complex.exp_neg, sub_mul,
    Complex.exp_sub]
  field_simp

/-- The ratio `(ζ^{κ₀} - ζ^m)/(1 - ζ^m) = e^{iπ/N₀} sin(π(ρ_m - 1)/N₀)/sin(πρ_m/N₀)`, written
without division. -/
lemma zeta_pow_kappa_sub (hp : QuotParams N₀ κ₀ t) {m : ℕ} (hm : 1 ≤ m) (hm' : m < κ₀) :
    zeta N₀ t ^ κ₀ - zeta N₀ t ^ m =
      Complex.exp ((π / N₀ : ℝ) * Complex.I) *
        ((sin (π * (rho N₀ t m - 1) / N₀) / sin (π * rho N₀ t m / N₀) : ℝ) : ℂ) *
        (1 - zeta N₀ t ^ m) := by
  have hN := Nat.zero_lt_of_lt hp.two_mul_lt
  obtain ⟨h2, hlt⟩ : (2 : ℝ) ≤ rho N₀ t m ∧ (rho N₀ t m : ℝ) < N₀ := mod_cast rho_mem hp hm hm'
  have hs : Complex.sin (π * rho N₀ t m / N₀ : ℝ) ≠ 0 := mod_cast (sin_pos_of_pos_of_lt_pi
    (by positivity) (by rw [div_lt_iff₀ (by positivity)]; gcongr)).ne'
  rw [zeta_pow_kappa hp, zeta_pow hN, Complex.ofReal_div (sin _), Complex.ofReal_sin,
    Complex.ofReal_sin, mul_div_assoc', div_mul_eq_mul_div, eq_div_iff hs]
  exact exp_sub_exp_mul_sin (by ring) (by ring) (by ring)

/-- **The phase of `γ_a`**: `γ_a = e^{iπa/N₀} c_a` for `a < κ₀`. -/
lemma gamma_eq (hp : QuotParams N₀ κ₀ t) {a : ℕ} (ha : a < κ₀) :
    gamma N₀ κ₀ t a = Complex.exp ((π * a / N₀ : ℝ) * Complex.I) * (gammaNorm N₀ t a : ℂ) := by
  induction a with
  | zero => simp [gamma_zero, gammaNorm]
  | succ a ih =>
    refine mul_left_cancel₀ (sub_ne_zero.2 (zeta_pow_ne_one hp (by lia) ha)) ?_
    rw [gammaNorm, prod_Icc_succ_top (by lia), ← gammaNorm, gamma_succ hp.one_le, ih (by lia),
      ← neg_sub (zeta N₀ t ^ κ₀), zeta_pow_kappa_sub hp (by lia) ha]
    push_cast [mul_add_one, add_div, add_mul, Complex.exp_add]
    ring

lemma gammaNorm_nonneg (hp : QuotParams N₀ κ₀ t) {a : ℕ} (ha : a < κ₀) :
    0 ≤ gammaNorm N₀ t a := by
  have hN := Nat.zero_lt_of_lt hp.two_mul_lt
  have h (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ N₀) : 0 ≤ sin (π * x / N₀) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ (by positivity)]; gcongr)
  refine prod_nonneg fun l hl => ?_
  obtain ⟨h2, hlt⟩ : (2 : ℝ) ≤ rho N₀ t l ∧ (rho N₀ t l : ℝ) < N₀ :=
    mod_cast rho_mem hp (mem_Icc.1 hl).1 ((mem_Icc.1 hl).2.trans_lt ha)
  exact div_nonneg (h _ (by linarith) (by linarith)) (h _ (by linarith) hlt.le)

/-- `Re(γ_a conj γ_b) = c_a c_b cos(π(a-b)/N₀) ≥ 0` for `a, b < κ₀`. -/
lemma re_gamma_mul_conj_nonneg (hp : QuotParams N₀ κ₀ t) {a b : ℕ} (ha : a < κ₀) (hb : b < κ₀) :
    0 ≤ (gamma N₀ κ₀ t a * conj (gamma N₀ κ₀ t b)).re := by
  obtain ⟨hN, hκ, ha', hb'⟩ : (0 : ℝ) < N₀ ∧ (2 * κ₀ : ℝ) < N₀ ∧ (a : ℝ) < κ₀ ∧ (b : ℝ) < κ₀ :=
    ⟨mod_cast Nat.zero_lt_of_lt hp.two_mul_lt, mod_cast hp.two_mul_lt, mod_cast ha, mod_cast hb⟩
  have hcos := cos_nonneg_of_mem_Icc (x := π * a / N₀ - π * b / N₀)
    ⟨by rw [← sub_div, le_div_iff₀ hN]; nlinarith [pi_pos],
      by rw [← sub_div, div_le_iff₀ hN]; nlinarith [pi_pos]⟩
  rw [cos_sub] at hcos
  rw [gamma_eq hp ha, gamma_eq hp hb]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination mul_nonneg (mul_nonneg (gammaNorm_nonneg hp ha) (gammaNorm_nonneg hp hb)) hcos

set_option doc.verso true in
/-- *Nonnegativity of the coefficients* (BPT, Lemma 3.6, in the weak form needed here):
$`\mu_m \ge 0` for every $`m`. -/
lemma mu_nonneg (hp : QuotParams N₀ κ₀ t) (m : ℤ) : 0 ≤ mu N₀ κ₀ t m := by
  refine div_nonneg ?_ (scale_pos hp).le
  simp only [conv, Complex.re_sum, apply_ite Complex.re, Complex.zero_re]
  exact sum_nonneg fun a ha => sum_nonneg fun b hb =>
    ite_nonneg (re_gamma_mul_conj_nonneg hp (mem_range.1 ha) (mem_range.1 hb)) le_rfl

end Research.SignUncertainty.UniformMinus
