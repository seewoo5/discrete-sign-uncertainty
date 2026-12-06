import SignUncertainty.Discrete.UniformMinus.CosinePoly
import ForMathlib.Algebra.Polynomial.QPochhammer
/-!
# The exponential coefficients `μ_m` of the quotient cosine polynomial

Lemma 4.3(3) of the manuscript, whose proof cites (11) and Lemma 3.7 of Bachoc–Pêcher–Thiéry
(C. Bachoc, A. Pêcher, A. Thiéry, *On the theta number of powers of cycle graphs*, Combinatorica
33 (2013), 297–317; arXiv:1103.0444v1 numbers the statements of §3 one lower from Definition 3.3
on, and has the same equation numbers). This file follows their proof of Lemma 3.7, with
`(k, d) = (N₀, κ₀)`. Their `t`, with `kv = 1 + td`, is ours.

Let `θ = 2πt/N₀` and `X = e^{iθ}` (`zeta`), so that `x = cos θ` is their (15) and the roots of
`L` are `T_s(x) = cos(sθ)`, `1 ≤ s < κ₀`. Their proof replaces `L` by the product
`∏_{s=1}^{κ₀-1} (y - T_s(x))`, which is `L` up to the positive factor `∏_s (1 - T_s(x))`; so it
needs neither their floor indices nor their Lemma 3.6.

* (16)–(17): with `2y = Y + 1/Y`,
  `∏_{s=1}^{κ₀-1} (Y - X^s)(Y - X^{-s}) = Y^{κ₀-1} ∑_{|ℓ|<κ₀} Q'_ℓ Y^ℓ` with `Q'_{-ℓ} = Q'_ℓ`.
  Here this product is `R = Q Q̄` (`rPoly`), with `Q(Y) = ∏_s (1 - X^s Y)` (`qPoly`) and `Q̄`
  its conjugate; `Q'_ℓ` is `conv ℓ` (`coeff_rPoly`), and the symmetry is `conv_neg`. The identity
  `2e^{iθ}(cos θ - cos φ) = (1 - e^{iφ}e^{iθ})(1 - e^{-iφ}e^{iθ})` turns (17) into
  `L(cos θ) = ∑ μ_m e^{imθ}` with `μ_m = Q'_m / (2^{κ₀-1} ∏_s (1 - T_s(x)))`
  (`cosPoly_cos_eq_sum`).
* (19)–(20): `P(Y) = (Y - 1) R(Y) = ∑_j C_j Y^j` (`pPoly`), so `C_j = Q'_{j-κ₀} - Q'_{j-κ₀+1}`
  (`coeff_pPoly`).
* (21): substituting `XY` for `Y` shifts the roots of `P`, which gives
  `(X^j - 1) C_j = (X^{j-κ₀} - X^{κ₀}) C_{j-1}` (`pPoly_mul_comp`, `coeff_pPoly_succ`).
* (22): `C_j sin(jθ/2) = sin((j/2 - κ₀)θ) C_{j-1}` (`coeff_pPoly_succ_mul_sin`).
* The sign computation at the end of their proof: `sin(jθ/2)` and `sin((j/2 - κ₀)θ)` have the
  same sign for `1 ≤ j ≤ κ₀ - 1` (`sin_mul_sin_pos`). From `C_0 = P(0) = -1`, (22) gives
  `C_j < 0` for `0 ≤ j ≤ κ₀ - 1` (`coeff_pPoly_re_neg`).
* (18): by (19)–(20) and the symmetry, `Q'_{ℓ-1} - Q'_ℓ = -C_{κ₀-ℓ} > 0` for `1 ≤ ℓ ≤ κ₀ - 1`
  (`conv_re_lt`), and `Q'_{κ₀-1} = -C_0 = 1` (`conv_kappa_sub_one`). So `Q'_ℓ ≥ 1` for
  `|ℓ| ≤ κ₀ - 1` (`one_le_conv_re`) and `μ_m ≥ 0` (`mu_nonneg`).

Their proof says in one sentence that (15), (19), (20) and (22) reduce (18) to the signs of the
sines for `1 ≤ j ≤ d - 1`; the last two items spell this out.
-/

open Real Finset
open scoped ComplexConjugate

namespace SignUncertainty.UniformMinus

/-- `X = e^{2πit/N₀}`, the variable `X` of Bachoc–Pêcher–Thiéry, with `2x = X + 1/X`. -/
noncomputable def zeta (N₀ : ℕ) (t : ℤ) : ℂ :=
  Complex.exp ((2 * π * t / N₀ : ℝ) * Complex.I)

/-- `Q(Y) = ∏_{s=1}^{κ₀-1} (1 - X^s Y)`. -/
noncomputable def qPoly (N₀ κ₀ : ℕ) (t : ℤ) : Polynomial ℂ :=
  Polynomial.qPochhammer (zeta N₀ t) (κ₀ - 1)

/-- The coefficients `γ_a` of `Q`. -/
noncomputable def gamma (N₀ κ₀ : ℕ) (t : ℤ) (a : ℕ) : ℂ :=
  (qPoly N₀ κ₀ t).coeff a

/-- The normalization `2^{κ₀-1} ∏_{s=1}^{κ₀-1} (1 - T_s(x)) = 2^{κ₀-1} ∏_s (1 - cos(2πts/N₀))`: the
factor `∏_s (1 - T_s(x)) > 0` of Bachoc–Pêcher–Thiéry, times `2^{κ₀-1}` from `2y = Y + 1/Y`. -/
noncomputable def scale (N₀ κ₀ : ℕ) (t : ℤ) : ℝ :=
  2 ^ (κ₀ - 1) * ∏ j ∈ Icc 1 (κ₀ - 1), (1 - cos (2 * π * t * j / N₀))

/-- The coefficient `Q'_m = ∑_{a+b=m+κ₀-1} γ_a conj γ_b` of (17) of Bachoc–Pêcher–Thiéry, the
coefficient of `e^{imθ}` in `scale · L(cos θ)`. -/
noncomputable def conv (N₀ κ₀ : ℕ) (t : ℤ) (m : ℤ) : ℂ :=
  ∑ a ∈ range κ₀, ∑ b ∈ range κ₀,
    if (a : ℤ) + b = m + (κ₀ - 1) then gamma N₀ κ₀ t a * conj (gamma N₀ κ₀ t b) else 0

/-- The signed exponential coefficients `μ_m` of `L(cos θ) = ∑_m μ_m e^{imθ}`; they vanish for
`|m| ≥ κ₀`. -/
noncomputable def mu (N₀ κ₀ : ℕ) (t : ℤ) (m : ℤ) : ℝ :=
  (conv N₀ κ₀ t m).re / scale N₀ κ₀ t

variable {N₀ κ₀ : ℕ} {t : ℤ}

private lemma zeta_pow_eq (n : ℕ) :
    zeta N₀ t ^ n = Complex.exp ((2 * π * t * n / N₀ : ℝ) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]; push_cast; ring_nf

private lemma conj_zeta_mul_zeta : conj (zeta N₀ t) * zeta N₀ t = 1 := by
  rw [zeta, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, neg_add_cancel, Complex.exp_zero]

/-! ### (16)–(17): the expansion `L(cos θ) = ∑ μ_m e^{imθ}` -/

lemma scale_pos (hp : QuotParams N₀ κ₀ t) : 0 < scale N₀ κ₀ t :=
  mul_pos (by positivity) (prod_pos fun j hj ↦ hp.one_sub_cos_pos (mem_Icc.1 hj).1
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
  refine prod_congr rfl fun j _ ↦ ?_
  rw [Complex.two_mul_exp_mul_cos_sub_cos, ← map_pow, zeta_pow_eq, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul, add_comm j 1]

/-- `scale · L(cos θ) = ∑_{|m| ≤ κ₀} Q'_m e^{imθ}`. -/
lemma scale_mul_cosPoly_cos (hp : QuotParams N₀ κ₀ t) (θ : ℝ) :
    ((scale N₀ κ₀ t * cosPoly N₀ κ₀ t (cos θ) : ℝ) : ℂ) =
      ∑ m ∈ Icc (-(κ₀ : ℤ)) κ₀, conv N₀ κ₀ t m * Complex.exp (m * θ * Complex.I) := by
  have hdeg : (qPoly N₀ κ₀ t).natDegree < κ₀ :=
    (Polynomial.natDegree_qPochhammer_le _ _).trans_lt (by lia [hp.one_le])
  refine (mul_left_cancel₀ (pow_ne_zero (κ₀ - 1) (Complex.exp_ne_zero (θ * Complex.I))) ?_).symm
  simp only [conv, gamma, sum_mul, mul_sum]
  rw [scale, cosPoly, prod_div_distrib, mul_assoc,
    mul_div_cancel₀ _ (right_ne_zero_of_mul (scale_pos hp).ne'), Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_prod, Complex.ofReal_ofNat, mul_left_comm, ← mul_assoc,
    ← mul_pow, ← eval_qPoly_mul_eval_conj, Polynomial.eval_eq_sum_range' hdeg,
    Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt hdeg), sum_mul_sum,
    sum_comm]
  refine sum_congr rfl fun a ha ↦ sum_comm.trans <| sum_congr rfl fun b hb ↦ ?_
  rw [sum_eq_single_of_mem ((a : ℤ) + b - (κ₀ - 1)) (by grind)
    fun m _ hm ↦ by rw [ite_eq_right (by lia), zero_mul, mul_zero], ite_eq_left (by ring)]
  simp only [← Complex.exp_nat_mul, Polynomial.coeff_map]
  rw [mul_left_comm, ← Complex.exp_add, mul_mul_mul_comm, ← Complex.exp_add]
  push_cast [Nat.cast_sub hp.one_le]
  ring_nf

set_option doc.verso true in
/-- *The exponential expansion* $`L(\cos\theta) = \sum_{|m| \le \kappa_0} \mu_m e^{im\theta}` with
real coefficients $`\mu_m`, where $`\mu_{\pm\kappa_0} = 0` (Lemma 4.3(3) of the manuscript). -/
lemma cosPoly_cos_eq_sum (hp : QuotParams N₀ κ₀ t) (θ : ℝ) :
    (cosPoly N₀ κ₀ t (cos θ) : ℂ) =
      ∑ m ∈ Icc (-(κ₀ : ℤ)) κ₀, (mu N₀ κ₀ t m : ℂ) * Complex.exp (m * θ * Complex.I) := by
  -- `conv` is real: swapping `a` and `b` conjugates each term.
  have hre (m : ℤ) : ((conv N₀ κ₀ t m).re : ℂ) = conv N₀ κ₀ t m := by
    refine Complex.conj_eq_iff_re.1 ?_
    simp only [conv, map_sum, apply_ite conj, map_mul, Complex.conj_conj, map_zero]
    rw [sum_comm]
    simp only [add_comm, mul_comm]
  simp only [mu, Complex.ofReal_div, hre, div_mul_eq_mul_div, ← sum_div,
    ← scale_mul_cosPoly_cos hp, Complex.ofReal_mul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (scale_pos hp).ne')]

/-- `Q'_m = 0` for `|m| ≥ κ₀`: no `a, b < κ₀` have `a + b = m + κ₀ - 1`. -/
lemma conv_eq_zero {m : ℤ} (hm : (κ₀ : ℤ) ≤ |m|) : conv N₀ κ₀ t m = 0 :=
  sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ite_eq_right (by grind [le_abs'])

/-- `μ_m = 0` for `|m| ≥ κ₀`. -/
lemma mu_eq_zero {m : ℤ} (hm : (κ₀ : ℤ) ≤ |m|) : mu N₀ κ₀ t m = 0 := by
  rw [mu, conv_eq_zero hm, Complex.zero_re, zero_div]

/-! ### (17)–(22) and (18): the proof of Lemma 3.7 of Bachoc–Pêcher–Thiéry -/

section BPT

open Polynomial

/-- `R(Y) = Q(Y) Q̄(Y) = ∏_{s=1}^{κ₀-1} (1 - X^s Y)(1 - X^{-s} Y)`, which is the product
`∏_{s=1}^{κ₀-1} (Y - X^s)(Y - X^{-s})` of (17) of Bachoc–Pêcher–Thiéry. -/
noncomputable def rPoly (N₀ κ₀ : ℕ) (t : ℤ) : ℂ[X] :=
  qPoly N₀ κ₀ t * (qPoly N₀ κ₀ t).map (starRingEnd ℂ)

/-- `P(Y) = (Y - 1) R(Y) = ∏_{s=-(κ₀-1)}^{κ₀-1} (Y - X^s) = ∑_j C_j Y^j`, (20) of
Bachoc–Pêcher–Thiéry. -/
noncomputable def pPoly (N₀ κ₀ : ℕ) (t : ℤ) : ℂ[X] :=
  rPoly N₀ κ₀ t * (X - C 1)

/-- (17): the coefficient of `Y^n` in `R` is `Q'_{n-(κ₀-1)}`. -/
lemma coeff_rPoly (hκ : 1 ≤ κ₀) (n : ℕ) :
    (rPoly N₀ κ₀ t).coeff n = conv N₀ κ₀ t (n - (κ₀ - 1)) := by
  have hγ {a : ℕ} (ha : κ₀ ≤ a) : (qPoly N₀ κ₀ t).coeff a = 0 :=
    Polynomial.coeff_qPochhammer_eq_zero _ (by lia)
  simp only [conv, sub_add_cancel, ← Nat.cast_add, Nat.cast_inj]
  rw [← sum_product' (range κ₀) (range κ₀) fun a b ↦
    if a + b = n then gamma N₀ κ₀ t a * conj (gamma N₀ κ₀ t b) else 0, ← sum_filter, rPoly,
    coeff_mul]
  simp only [coeff_map]
  refine (sum_subset (fun x hx ↦ HasAntidiagonal.mem_antidiagonal.2 (mem_filter.1 hx).2)
    fun x hx hx' ↦ ?_).symm
  simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal.1 hx, and_true,
    not_and_or, not_lt] at hx'
  rcases hx' with h | h <;> simp only [hγ h, zero_mul, map_zero, mul_zero]

/-- The symmetry `Q'_{-ℓ} = Q'_ℓ` of (17): `R` is a palindrome, since reversing the coefficients of
`Q(Y) = ∏_s (1 - X^s Y)` gives `∏_s (-X^s) · Q̄(Y)` (`reflect_qPochhammer`), and
`∏_s (-X^s)(-X^{-s}) = 1`. -/
lemma conv_neg (hκ : 1 ≤ κ₀) (m : ℤ) : conv N₀ κ₀ t (-m) = conv N₀ κ₀ t m := by
  rcases le_or_gt (κ₀ : ℤ) |m| with hm | hm
  · rw [conv_eq_zero hm, conv_eq_zero (by rwa [abs_neg])]
  have hζ : conj (zeta N₀ t) * zeta N₀ t = 1 := conj_zeta_mul_zeta
  have hc : (∏ j ∈ range (κ₀ - 1), -zeta N₀ t ^ (j + 1)) *
      ∏ j ∈ range (κ₀ - 1), -conj (zeta N₀ t) ^ (j + 1) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun j _ ↦ by rw [neg_mul_neg, ← mul_pow, mul_comm, hζ, one_pow]
  have hR : reflect (κ₀ - 1 + (κ₀ - 1)) (rPoly N₀ κ₀ t) = rPoly N₀ κ₀ t := by
    rw [rPoly, qPoly, map_qPochhammer, reflect_mul _ _ (natDegree_qPochhammer_le _ _)
      (natDegree_qPochhammer_le _ _), reflect_qPochhammer ((mul_comm _ _).trans hζ),
      reflect_qPochhammer hζ, mul_mul_mul_comm, ← C_mul, hc, C_1, one_mul, mul_comm]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = m + (κ₀ - 1) :=
    ⟨(m + (κ₀ - 1)).toNat, Int.toNat_of_nonneg (by grind [abs_lt])⟩
  have hn' : n ≤ κ₀ - 1 + (κ₀ - 1) := by grind [abs_lt]
  have h1 := coeff_rPoly (N₀ := N₀) (t := t) hκ n
  have h2 := coeff_rPoly (N₀ := N₀) (t := t) hκ (κ₀ - 1 + (κ₀ - 1) - n)
  rw [← hR, coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn'] at h2
  rw [show m = n - (κ₀ - 1) by lia, ← h1, h2]
  congr 1
  push_cast [hn', Nat.cast_sub hκ]
  ring

/-- (19)–(20): `C_j = Q'_{j-κ₀} - Q'_{j-κ₀+1}`, the coefficient of `Y^j` in
`P(Y) = (Y - 1) R(Y)`. -/
lemma coeff_pPoly (hκ : 1 ≤ κ₀) (j : ℕ) :
    (pPoly N₀ κ₀ t).coeff j = conv N₀ κ₀ t (j - κ₀) - conv N₀ κ₀ t (j - κ₀ + 1) := by
  cases j with
  | zero =>
    simp [pPoly, mul_coeff_zero, coeff_rPoly hκ, conv_eq_zero (N₀ := N₀) (t := t) (m := -κ₀)]
    ring_nf
  | succ j =>
    rw [pPoly, coeff_mul_X_sub_C, mul_one, coeff_rPoly hκ, coeff_rPoly hκ]
    push_cast
    ring_nf

/-- (20)–(21): substituting `XY` for `Y` shifts the roots `X^s` of `P` by one:
`(1 - X^{-(κ₀-1)} Y) P(XY) = (1 - X^{κ₀} Y) P(Y)`. Bachoc–Pêcher–Thiéry multiply it by
`-X^{κ₀-1}`, which gives `(Y - X^{κ₀-1}) P(XY) = (X^{2κ₀-1} Y - X^{κ₀-1}) P(Y)`. -/
lemma pPoly_mul_comp (hκ : 1 ≤ κ₀) :
    (1 - C (conj (zeta N₀ t) ^ (κ₀ - 1)) * X) * (pPoly N₀ κ₀ t).comp (C (zeta N₀ t) * X) =
      (1 - C (zeta N₀ t ^ κ₀) * X) * pPoly N₀ κ₀ t := by
  have hζ : conj (zeta N₀ t) * zeta N₀ t = 1 := conj_zeta_mul_zeta
  simp only [pPoly, rPoly, qPoly, map_qPochhammer]
  generalize zeta N₀ t = ζ at hζ ⊢
  have hQ := qPochhammer_mul_comp ζ (κ₀ - 1)
  have hQ' := congrArg (·.comp (C ζ * X)) (qPochhammer_mul_comp (conj ζ) (κ₀ - 1))
  simp only [mul_comp, sub_comp, one_comp, C_comp, X_comp, comp_assoc, ← mul_assoc, ← C_mul, hζ,
    C_1, one_mul, comp_X] at hQ'
  rw [Nat.sub_add_cancel hκ] at hQ hQ'
  have hc : conj ζ ^ κ₀ * ζ = conj ζ ^ (κ₀ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hκ, pow_succ, mul_assoc, hζ, mul_one]
  rw [hc] at hQ'
  refine mul_left_cancel₀ (a := 1 - C ζ * X)
    (fun h ↦ by simpa using congrArg (fun p ↦ p.coeff 0) h) ?_
  simp only [mul_comp, sub_comp, one_comp, X_comp, C_1]
  linear_combination
    (1 - C (conj ζ ^ (κ₀ - 1)) * X) * (qPochhammer (conj ζ) (κ₀ - 1)).comp (C ζ * X) *
      (C ζ * X - 1) * hQ -
    (1 - C (ζ ^ κ₀) * X) * qPochhammer ζ (κ₀ - 1) * (C ζ * X - 1) * hQ'

/-- (21): `(X^{j+1} - 1) C_{j+1} = (X^{j+1-κ₀} - X^{κ₀}) C_j`, with `X^{-1} = X̄`. -/
lemma coeff_pPoly_succ (hκ : 1 ≤ κ₀) (j : ℕ) :
    (zeta N₀ t ^ (j + 1) - 1) * (pPoly N₀ κ₀ t).coeff (j + 1) =
      (conj (zeta N₀ t) ^ (κ₀ - 1) * zeta N₀ t ^ j - zeta N₀ t ^ κ₀) *
        (pPoly N₀ κ₀ t).coeff j := by
  have h := congrArg (·.coeff (j + 1)) (pPoly_mul_comp (N₀ := N₀) (t := t) hκ)
  simp only [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul,
    comp_C_mul_X_coeff] at h
  linear_combination h

private lemma exp_sub_exp {a b c d : ℝ} (hc : c = (a + b) / 2) (hd : d = (a - b) / 2) :
    Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      2 * Complex.I * Complex.exp (c * Complex.I) * (sin d : ℂ) := by
  subst hc hd
  have ha : Complex.exp (a * Complex.I) =
      Complex.exp ((a + b) / 2 * Complex.I) * Complex.exp ((a - b) / 2 * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hb : Complex.exp (b * Complex.I) =
      Complex.exp ((a + b) / 2 * Complex.I) * Complex.exp (-((a - b : ℂ) / 2) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  push_cast
  rw [ha, hb, Complex.sin]
  linear_combination (Complex.exp ((a + b) / 2 * Complex.I) * (Complex.exp ((a - b : ℂ) / 2 *
    Complex.I) - Complex.exp (-((a - b : ℂ) / 2) * Complex.I))) * Complex.I_sq

/-- (22): with `X = e^{iθ}` and `θ = 2πt/N₀`, `C_{j+1} sin((j+1)θ/2) = sin(((j+1)/2 - κ₀)θ) C_j`. -/
lemma coeff_pPoly_succ_mul_sin (hκ : 1 ≤ κ₀) (j : ℕ) :
    (pPoly N₀ κ₀ t).coeff (j + 1) * (sin (π * t * (j + 1 : ℕ) / N₀) : ℂ) =
      (sin (π * t * ((j + 1 : ℕ) - 2 * κ₀) / N₀) : ℂ) * (pPoly N₀ κ₀ t).coeff j := by
  have h := coeff_pPoly_succ (N₀ := N₀) (t := t) hκ j
  have h1 : zeta N₀ t ^ (j + 1) - 1 = 2 * Complex.I *
      Complex.exp ((π * t * (j + 1 : ℕ) / N₀ : ℝ) * Complex.I) *
        (sin (π * t * (j + 1 : ℕ) / N₀) : ℂ) := by
    rw [zeta_pow_eq, show (1 : ℂ) = Complex.exp ((0 : ℝ) * Complex.I) by simp]
    exact exp_sub_exp (by ring) (by ring)
  have h2 : conj (zeta N₀ t) ^ (κ₀ - 1) * zeta N₀ t ^ j - zeta N₀ t ^ κ₀ = 2 * Complex.I *
      Complex.exp ((π * t * (j + 1 : ℕ) / N₀ : ℝ) * Complex.I) *
        (sin (π * t * ((j + 1 : ℕ) - 2 * κ₀) / N₀) : ℂ) := by
    have hconj : conj (zeta N₀ t) ^ (κ₀ - 1) * zeta N₀ t ^ j =
        Complex.exp ((2 * π * t * ((j + 1 : ℕ) - κ₀) / N₀ : ℝ) * Complex.I) := by
      rw [zeta_pow_eq, ← map_pow, zeta_pow_eq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_add]
      congr 1
      push_cast [Nat.cast_sub hκ]
      ring
    rw [hconj, zeta_pow_eq]
    exact exp_sub_exp (by ring) (by ring)
  rw [h1, h2] at h
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.exp_ne_zero ((π * t * (j + 1 : ℕ) / N₀ : ℝ) * Complex.I))) ?_
  linear_combination h

/-- The sign computation at the end of the proof of Lemma 3.7 of Bachoc–Pêcher–Thiéry: for
`1 ≤ j ≤ κ₀ - 1`, `sin(jθ/2)` and `sin((j/2 - κ₀)θ)`, `θ = 2πt/N₀`, have the same sign. Write
`jv = κ₀ n + e` with `0 < e < κ₀`, where `t κ₀ + 1 = N₀ v` (their `N` and `ε` are `n` and
`e/κ₀`). Then `jθ/2 = nπ + π(eN₀ - j)/(κ₀N₀)` and
`(j/2 - κ₀)θ = (n - 2v)π + π(eN₀ - j + 2κ₀)/(κ₀N₀)`, and both fractions lie strictly between
`0` and `1`. -/
lemma sin_mul_sin_pos (hp : QuotParams N₀ κ₀ t) {j : ℕ} (hj : 1 ≤ j) (hj' : j < κ₀) :
    0 < sin (π * t * j / N₀) * sin (π * t * (j - 2 * κ₀) / N₀) := by
  obtain ⟨v, hv⟩ := hp.inv
  have h2 := hp.two_mul_lt
  have hcop : IsCoprime (κ₀ : ℤ) v := ⟨-t, N₀, by linear_combination -hv⟩
  have hκ : (0 : ℤ) < κ₀ := by lia
  obtain ⟨n, e, hdiv, he0, he1⟩ : ∃ n e : ℤ, e + κ₀ * n = j * v ∧ 0 ≤ e ∧ e < κ₀ :=
    ⟨_, _, Int.emod_add_mul_ediv _ _, Int.emod_nonneg _ hκ.ne', Int.emod_lt_of_pos _ hκ⟩
  -- `e ≠ 0`, since `κ₀` is prime to `v` and does not divide `j`.
  have he : 1 ≤ e := by
    refine lt_of_le_of_ne he0 fun h ↦ ?_
    have := Int.le_of_dvd (by lia) (hcop.dvd_of_dvd_mul_right
      (⟨n, by linear_combination -hdiv - h⟩ : (κ₀ : ℤ) ∣ j * v))
    lia
  have hB₁ : 0 < e * N₀ - j := by nlinarith
  have hB₂ : e * N₀ - j + 2 * κ₀ < κ₀ * N₀ := by
    nlinarith [mul_le_mul_of_nonneg_right (show e ≤ (κ₀ : ℤ) - 1 by lia)
      (show (0 : ℤ) ≤ N₀ by positivity)]
  have hN : (0 : ℝ) < N₀ := by exact_mod_cast (show 0 < N₀ by lia)
  have hκR : (0 : ℝ) < κ₀ := by exact_mod_cast hκ
  have hvR : (t : ℝ) * κ₀ + 1 = N₀ * v := by exact_mod_cast hv
  have hdR : (e : ℝ) + κ₀ * n = j * v := by exact_mod_cast hdiv
  have e1 : π * t * j / N₀ = π * ((e * N₀ - j : ℤ) / (κ₀ * N₀)) + n * π := by
    rw [div_eq_iff hN.ne']; push_cast; field_simp
    linear_combination j * hvR - N₀ * hdR
  have e2 : π * t * (j - 2 * κ₀) / N₀ =
      π * ((e * N₀ - j + 2 * κ₀ : ℤ) / (κ₀ * N₀)) + ((n - 2 * v : ℤ) : ℝ) * π := by
    rw [div_eq_iff hN.ne']; push_cast; field_simp
    linear_combination (j - 2 * κ₀) * hvR - N₀ * hdR
  have hpos (B : ℤ) (h0 : 0 < B) (h1 : B < κ₀ * N₀) : 0 < sin (π * (B / (κ₀ * N₀))) := by
    have : (B : ℝ) < κ₀ * N₀ := by exact_mod_cast h1
    have h0' : (0 : ℝ) < B := by exact_mod_cast h0
    exact sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [mul_lt_iff_lt_one_right pi_pos, div_lt_one (by positivity)]; exact this)
  rw [e1, e2, sin_add_int_mul_pi, sin_add_int_mul_pi, mul_mul_mul_comm, ← zpow_add₀ (by norm_num),
    Even.neg_one_zpow ⟨n - v, by ring⟩, one_mul]
  exact mul_pos (hpos _ hB₁ (by linarith)) (hpos _ (by linarith) hB₂)

/-- `C_j < 0` for `0 ≤ j ≤ κ₀ - 1`: `C_0 = P(0) = ∏_s (-X^s) = -1`, and by (22) each `C_j` with
`1 ≤ j ≤ κ₀ - 1` has the sign of `C_{j-1}` (`sin_mul_sin_pos`). -/
lemma coeff_pPoly_re_neg (hp : QuotParams N₀ κ₀ t) {j : ℕ} (hj : j < κ₀) :
    ((pPoly N₀ κ₀ t).coeff j).re < 0 := by
  induction j with
  | zero =>
    have : (pPoly N₀ κ₀ t).coeff 0 = -1 := by
      simp [pPoly, rPoly, qPoly, mul_coeff_zero, coeff_map, coeff_qPochhammer_zero]
    simp [this]
  | succ j ih =>
    have h := congrArg Complex.re (coeff_pPoly_succ_mul_sin (N₀ := N₀) (t := t) hp.one_le j)
    simp only [Complex.re_mul_ofReal, Complex.re_ofReal_mul] at h
    have hs := sin_mul_sin_pos hp le_add_self hj
    have hc := ih (by lia)
    generalize ((pPoly N₀ κ₀ t).coeff (j + 1)).re = a at h ⊢
    generalize ((pPoly N₀ κ₀ t).coeff j).re = b at h hc
    generalize sin (π * t * (j + 1 : ℕ) / N₀) = x at h hs
    generalize sin (π * t * ((j + 1 : ℕ) - 2 * κ₀) / N₀) = y at h hs
    have hy : y ≠ 0 := by rintro rfl; simp at hs
    have : a * (x * y) = y ^ 2 * b := by linear_combination y * h
    nlinarith [sq_pos_of_ne_zero hy]

/-- (18): `Q'_{ℓ+1} < Q'_ℓ` for `ℓ + 1 ≤ κ₀ - 1`. By (19)–(20) and the symmetry,
`Q'_{ℓ+1} - Q'_ℓ = Q'_{-(ℓ+1)} - Q'_{-ℓ} = C_{κ₀-ℓ-1} < 0`. -/
lemma conv_re_lt (hp : QuotParams N₀ κ₀ t) {ℓ : ℕ} (hℓ : ℓ + 1 < κ₀) :
    (conv N₀ κ₀ t (ℓ + 1 : ℕ)).re < (conv N₀ κ₀ t ℓ).re := by
  have h := coeff_pPoly_re_neg hp (j := κ₀ - (ℓ + 1)) (by lia)
  rw [coeff_pPoly hp.one_le, Complex.sub_re, show ((κ₀ - (ℓ + 1) : ℕ) : ℤ) - κ₀ = -(ℓ + 1 : ℕ) by
    lia, show -((ℓ + 1 : ℕ) : ℤ) + 1 = -ℓ by lia, conv_neg hp.one_le,
    conv_neg hp.one_le] at h
  exact sub_neg.1 h

/-- `Q'_{κ₀-1} = 1`: by the symmetry and (19)–(20), `Q'_{κ₀-1} = Q'_{-(κ₀-1)} = -C_0`. -/
lemma conv_kappa_sub_one (hκ : 1 ≤ κ₀) : conv N₀ κ₀ t (κ₀ - 1 : ℕ) = 1 := by
  have h := coeff_pPoly (N₀ := N₀) (t := t) hκ 0
  rw [show (pPoly N₀ κ₀ t).coeff 0 = -1 by
      simp [pPoly, rPoly, qPoly, mul_coeff_zero, coeff_map, coeff_qPochhammer_zero],
    Nat.cast_zero, zero_sub, conv_eq_zero (by simp), zero_sub,
    show -(κ₀ : ℤ) + 1 = -(κ₀ - 1 : ℕ) by lia, conv_neg hκ] at h
  exact (neg_inj.1 h).symm

/-- (18) and `Q'_{κ₀-1} = 1` give `Q'_ℓ ≥ 1` for `0 ≤ ℓ ≤ κ₀ - 1`. -/
lemma one_le_conv_re (hp : QuotParams N₀ κ₀ t) {ℓ : ℕ} (hℓ : ℓ < κ₀) :
    1 ≤ (conv N₀ κ₀ t ℓ).re := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = κ₀ - 1 - k := ⟨κ₀ - 1 - ℓ, by lia⟩
  induction k with
  | zero => simp [conv_kappa_sub_one hp.one_le]
  | succ k ih =>
    rcases lt_or_ge k (κ₀ - 1) with hk | hk
    · have := conv_re_lt hp (ℓ := κ₀ - 1 - (k + 1)) (by lia)
      rw [show κ₀ - 1 - (k + 1) + 1 = κ₀ - 1 - k by lia] at this
      linarith [ih (by lia)]
    · rw [show κ₀ - 1 - (k + 1) = κ₀ - 1 - k by lia]
      exact ih (by lia)

set_option doc.verso true in
/-- *Nonnegativity of the coefficients*: $`\mu_m \ge 0` for every $`m`. This is the sign assertion
of Lemma 4.3(3) of the manuscript, which cites (11) and Lemma 3.7 of Bachoc–Pêcher–Thiéry; the
proof follows theirs. -/
lemma mu_nonneg (hp : QuotParams N₀ κ₀ t) (m : ℤ) : 0 ≤ mu N₀ κ₀ t m := by
  rcases le_or_gt (κ₀ : ℤ) |m| with hm | hm
  · rw [mu_eq_zero hm]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  all_goals
    rw [mu]
    try rw [conv_neg hp.one_le]
    exact div_nonneg (zero_le_one.trans (one_le_conv_re hp (by simp at hm; lia)))
      (scale_pos hp).le

end BPT

end SignUncertainty.UniformMinus
