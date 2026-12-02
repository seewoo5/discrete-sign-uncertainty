import SignUncertainty.Discrete.UniformMinus.CosinePoly
import ForMathlib.Algebra.Polynomial.QPochhammer
/-!
# The exponential coefficients `μ_m` of the quotient cosine polynomial

Lemma 4.3(3) of the manuscript, whose proof cites (11) and Lemma 3.6 of Bachoc–Pêcher–Thiéry
(C. Bachoc, A. Pêcher, A. Thiéry, *On the theta number of powers of cycle graphs*, Combinatorica
33 (2013), arXiv:1103.0444v1). This file follows their proof of Lemma 3.6, with
`(k, d) = (N₀, κ₀)`. Their `t`, with `t d ≡ -1 (mod k)`, is ours.

Let `θ = 2πt/N₀` and `X = e^{iθ}` (`zeta`), so that `x = cos θ` is their (15) and the roots of
`L` are `T_s(x) = cos(sθ)`, `1 ≤ s < κ₀`. Their proof replaces `L` by the product
`∏_{s=1}^{κ₀-1} (y - T_s(x))`, which is `L` itself up to the factor
`P(1) = 2^{κ₀-1} ∏_s (1 - cos(sθ)) > 0` (`scale`); so it needs neither their floor indices nor
their Lemma 3.5.

* (16)–(17): with `2y = Y + 1/Y`,
  `∏_{s=1}^{κ₀-1} (Y - X^s)(Y - X^{-s}) = Y^{κ₀-1} ∑_{|ℓ|<κ₀} Q'_ℓ Y^ℓ`. Here this product is
  `R = Q Q̄` (`rPoly`), with `Q(Y) = ∏_s (1 - X^s Y)` (`qPoly`) and `Q̄` its conjugate, and `Q'_ℓ`
  is `conv ℓ` (`coeff_rPoly`). The identity `2e^{iθ}(cos θ - cos φ) =
  (1 - e^{iφ}e^{iθ})(1 - e^{-iφ}e^{iθ})` turns it into `L(cos θ) = ∑ μ_m e^{imθ}` with
  `μ_m = Q'_m / P(1)` (`cosPoly_cos_eq_sum`).
* (19)–(20): `P(Y) = (Y - 1) R(Y) = ∑_j C_j Y^j` (`pPoly`), so `C_j = Q'_{j-κ₀} - Q'_{j-κ₀+1}`.
* (21): substituting `XY` for `Y` shifts the roots of `P`, which gives
  `(X^j - 1) C_j = (X^{j-κ₀} - X^{κ₀}) C_{j-1}` (`pPoly_mul_comp`, `coeff_pPoly_succ`).
* (22): `C_j sin(jθ/2) = sin((j/2 - κ₀)θ) C_{j-1}` (`coeff_pPoly_succ_mul_sin`).
* The sign computation at the end of their proof: `sin(jθ/2)` and `sin((j/2 - κ₀)θ)` have the
  same sign for `1 ≤ j < 2κ₀`, `j ≠ κ₀` (`sin_mul_sin_pos`).
* (18): hence `C_j < 0` for `j < κ₀` and `C_j > 0` for `κ₀ ≤ j < 2κ₀` (`coeff_pPoly_re`), so
  `Q'_0 ≥ Q'_1 ≥ ⋯ ≥ Q'_{κ₀-1} ≥ 0` and `Q'_0 ≥ Q'_{-1} ≥ ⋯ ≥ Q'_{-(κ₀-1)} ≥ 0`, and
  `μ_m ≥ 0` (`mu_nonneg`).

Bachoc–Pêcher–Thiéry state (18) for `ℓ ≥ 0` and get `ℓ < 0` from the symmetry
`Q'_{-ℓ} = Q'_ℓ`, which holds by their definition of `Q'_ℓ` through Chebyshev coefficients.
Here the recurrence (21) starts at `C_0 = -1` and runs through `j = κ₀`, where the ratio of the
two sines is `-1`; their sign computation, written for `1 ≤ j < κ₀`, applies verbatim to
`κ₀ < j < 2κ₀`.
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

/-- The normalization `P(1) = 2^{κ₀-1} ∏_{j=1}^{κ₀-1} (1 - cos(2πtj/N₀))`. -/
noncomputable def scale (N₀ κ₀ : ℕ) (t : ℤ) : ℝ :=
  2 ^ (κ₀ - 1) * ∏ j ∈ Icc 1 (κ₀ - 1), (1 - cos (2 * π * t * j / N₀))

/-- The coefficient `Q'_m = ∑_{a+b=m+κ₀-1} γ_a conj γ_b` of `e^{imθ}` in `P(1) L(cos θ)`, (17) of
Bachoc–Pêcher–Thiéry. -/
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

/-- `P(1) L(cos θ) = ∑_{|m| ≤ κ₀} conv_m e^{imθ}`. -/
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

/-- `μ_m = 0` for `|m| ≥ κ₀`: no `a, b < κ₀` have `a + b = m + κ₀ - 1`. -/
lemma mu_eq_zero {m : ℤ} (hm : (κ₀ : ℤ) ≤ |m|) : mu N₀ κ₀ t m = 0 := by
  rw [mu, conv, sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ite_eq_right (by grind [le_abs']),
    Complex.zero_re, zero_div]

/-! ### (18)–(22): the proof of Lemma 3.6 of Bachoc–Pêcher–Thiéry -/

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

/-- (20)–(21): substituting `XY` for `Y` shifts the roots `X^s` of `P` by one:
`(1 - X^{-(κ₀-1)} Y) P(XY) = (1 - X^{κ₀} Y) P(Y)`. Bachoc–Pêcher–Thiéry multiply it by
`-X^{κ₀-1}`, which gives `(Y - X^{κ₀-1}) P(XY) = (X^{2κ₀-1} Y - X^{κ₀-1}) P(Y)`. -/
lemma pPoly_mul_comp (hκ : 1 ≤ κ₀) :
    (1 - C (conj (zeta N₀ t) ^ (κ₀ - 1)) * X) * (pPoly N₀ κ₀ t).comp (C (zeta N₀ t) * X) =
      (1 - C (zeta N₀ t ^ κ₀) * X) * pPoly N₀ κ₀ t := by
  have hζ : conj (zeta N₀ t) * zeta N₀ t = 1 := by
    rw [zeta, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_add_cancel, Complex.exp_zero]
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

/-- The sign computation at the end of the proof of Lemma 3.6 of Bachoc–Pêcher–Thiéry: for
`1 ≤ j < 2κ₀` and `j ≠ κ₀`, `sin(jθ/2)` and `sin((j/2 - κ₀)θ)`, `θ = 2πt/N₀`, have the same sign.
Write `jv = κ₀ n + e` with `0 < e < κ₀`, where `t κ₀ + 1 = N₀ v`. Then
`jθ/2 = nπ + π(eN₀ - j)/(κ₀N₀)` and `(j/2 - κ₀)θ = (n - 2v)π + π(eN₀ - j + 2κ₀)/(κ₀N₀)`, and both
fractions lie strictly between `0` and `1`. -/
lemma sin_mul_sin_pos (hp : QuotParams N₀ κ₀ t) {j : ℕ} (hj : 1 ≤ j) (hj' : j < 2 * κ₀)
    (hjκ : j ≠ κ₀) : 0 < sin (π * t * j / N₀) * sin (π * t * (j - 2 * κ₀) / N₀) := by
  obtain ⟨v, hv⟩ := hp.inv
  have h2 := hp.two_mul_lt
  have hcop : IsCoprime (κ₀ : ℤ) v := ⟨-t, N₀, by linear_combination -hv⟩
  have hκ : (0 : ℤ) < κ₀ := by have := hp.one_le; lia
  obtain ⟨n, e, hdiv, he0, he1⟩ : ∃ n e : ℤ, e + κ₀ * n = j * v ∧ 0 ≤ e ∧ e < κ₀ :=
    ⟨_, _, Int.emod_add_mul_ediv _ _, Int.emod_nonneg _ hκ.ne', Int.emod_lt_of_pos _ hκ⟩
  have he : 1 ≤ e := by
    refine lt_of_le_of_ne he0 fun h ↦ hjκ ?_
    obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_right
      (⟨n, by linear_combination -hdiv - h⟩ : (κ₀ : ℤ) ∣ j * v)
    have hc1 : c = 1 := by
      rcases lt_trichotomy c 1 with h' | h' | h' <;> [nlinarith; exact h'; nlinarith]
    have : (j : ℤ) = κ₀ := by rw [hc, hc1, mul_one]
    exact_mod_cast this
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

/-- At `j = κ₀` the sine `sin(κ₀θ/2) = sin(πtκ₀/N₀)` does not vanish, since `tκ₀ ≡ -1 (mod N₀)`;
there the ratio of the two sines in (22) is `-1`. -/
lemma sin_kappa_ne_zero (hp : QuotParams N₀ κ₀ t) : sin (π * t * κ₀ / N₀) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have hN : (N₀ : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hp.two_mul_lt).ne'
  have hR : (t : ℝ) * κ₀ = n * N₀ := by
    field_simp at hn
    nlinarith [pi_pos]
  have h1 : (N₀ : ℤ) ∣ 1 := by
    have hinv := hp.inv
    rw [show t * κ₀ = n * N₀ by exact_mod_cast hR] at hinv
    exact (dvd_add_right (dvd_mul_left (N₀ : ℤ) n)).1 hinv
  have := Int.le_of_dvd one_pos h1
  have := hp.two_mul_lt
  have := hp.one_le
  lia

/-- (18) and its mirror image, in terms of the coefficients `C_j` of `P`: `C_j < 0` for `j < κ₀`
and `C_j > 0` for `κ₀ ≤ j < 2κ₀`. By induction on `j` from `C_0 = -1`, using (22) and
`sin_mul_sin_pos`; at `j = κ₀` the sign changes. -/
lemma coeff_pPoly_re (hp : QuotParams N₀ κ₀ t) {j : ℕ} (hj : j < 2 * κ₀) :
    (j < κ₀ → ((pPoly N₀ κ₀ t).coeff j).re < 0) ∧
      (κ₀ ≤ j → 0 < ((pPoly N₀ κ₀ t).coeff j).re) := by
  have hκ := hp.one_le
  induction j with
  | zero =>
    have : (pPoly N₀ κ₀ t).coeff 0 = -1 := by
      simp [pPoly, rPoly, qPoly, mul_coeff_zero, coeff_map, coeff_qPochhammer_zero]
    simp only [this, Complex.neg_re, Complex.one_re]
    exact ⟨fun _ ↦ by norm_num, fun h ↦ absurd h (by lia)⟩
  | succ j ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (by lia)
    have h := congrArg Complex.re (coeff_pPoly_succ_mul_sin (N₀ := N₀) (t := t) hκ j)
    simp only [Complex.re_mul_ofReal, Complex.re_ofReal_mul] at h
    rcases lt_trichotomy (j + 1) κ₀ with hlt | heq | hgt
    · have hs := sin_mul_sin_pos hp (le_add_self) hj hlt.ne
      refine ⟨fun _ ↦ ?_, fun h' ↦ absurd h' (by lia)⟩
      have hc := ih₁ (by lia)
      generalize ((pPoly N₀ κ₀ t).coeff (j + 1)).re = a at h ⊢
      generalize ((pPoly N₀ κ₀ t).coeff j).re = b at h hc
      generalize sin (π * t * (j + 1 : ℕ) / N₀) = x at h hs
      generalize sin (π * t * ((j + 1 : ℕ) - 2 * κ₀) / N₀) = y at h hs
      have hy : y ≠ 0 := by rintro rfl; simp at hs
      have : a * (x * y) = y ^ 2 * b := by linear_combination y * h
      nlinarith [sq_pos_of_ne_zero hy]
    · have hs := sin_kappa_ne_zero hp
      rw [← heq] at hs
      have hs' : sin (π * t * ((j + 1 : ℕ) - 2 * κ₀) / N₀) = -sin (π * t * (j + 1 : ℕ) / N₀) := by
        rw [← sin_neg]; congr 1; rw [← heq]; push_cast; ring
      rw [hs'] at h
      refine ⟨fun h' ↦ absurd h' (by lia), fun _ ↦ ?_⟩
      have := ih₁ (by lia)
      have : ((pPoly N₀ κ₀ t).coeff (j + 1)).re = -((pPoly N₀ κ₀ t).coeff j).re :=
        mul_right_cancel₀ hs (by linear_combination h)
      linarith
    · have hs := sin_mul_sin_pos hp (le_add_self) hj hgt.ne'
      refine ⟨fun h' ↦ absurd h' (by lia), fun _ ↦ ?_⟩
      have hc := ih₂ (by lia)
      generalize ((pPoly N₀ κ₀ t).coeff (j + 1)).re = a at h ⊢
      generalize ((pPoly N₀ κ₀ t).coeff j).re = b at h hc
      generalize sin (π * t * (j + 1 : ℕ) / N₀) = x at h hs
      generalize sin (π * t * ((j + 1 : ℕ) - 2 * κ₀) / N₀) = y at h hs
      have hy : y ≠ 0 := by rintro rfl; simp at hs
      have : a * (x * y) = y ^ 2 * b := by linear_combination y * h
      nlinarith [sq_pos_of_ne_zero hy]

/-- (18): `Q'_ℓ ≥ 0`, as the coefficients of `R`. From `C_{n+1} = R_n - R_{n+1}`, the `R_n` increase
for `n < κ₀` from `R_0 = 1` and decrease for `n ≥ κ₀ - 1` to `R_{2κ₀-1} = 0`. -/
lemma coeff_rPoly_re_nonneg (hp : QuotParams N₀ κ₀ t) (n : ℕ) :
    0 ≤ ((rPoly N₀ κ₀ t).coeff n).re := by
  have hκ := hp.one_le
  have hC (i : ℕ) : ((pPoly N₀ κ₀ t).coeff (i + 1)).re =
      ((rPoly N₀ κ₀ t).coeff i).re - ((rPoly N₀ κ₀ t).coeff (i + 1)).re := by
    rw [pPoly, coeff_mul_X_sub_C, mul_one, Complex.sub_re]
  have hdeg : (rPoly N₀ κ₀ t).natDegree ≤ 2 * (κ₀ - 1) := by
    have h1 : (qPoly N₀ κ₀ t).natDegree ≤ κ₀ - 1 := natDegree_qPochhammer_le _ _
    have h2 := (natDegree_map_le (f := starRingEnd ℂ) (p := qPoly N₀ κ₀ t)).trans h1
    exact natDegree_mul_le.trans (by lia)
  have hleft (n : ℕ) (hn : n < κ₀) : 0 ≤ ((rPoly N₀ κ₀ t).coeff n).re := by
    induction n with
    | zero => simp [rPoly, qPoly, mul_coeff_zero, coeff_map, coeff_qPochhammer_zero]
    | succ n ih =>
      have := (coeff_pPoly_re hp (j := n + 1) (by lia)).1 hn
      rw [hC] at this
      linarith [ih (by lia)]
  have hright (k : ℕ) (hk : k ≤ κ₀) : 0 ≤ ((rPoly N₀ κ₀ t).coeff (2 * κ₀ - 1 - k)).re := by
    induction k with
    | zero => rw [coeff_eq_zero_of_natDegree_lt (by lia)]; simp
    | succ k ih =>
      obtain ⟨m, hm, hm'⟩ : ∃ m, 2 * κ₀ - 1 - k = m + 1 ∧ 2 * κ₀ - 1 - (k + 1) = m :=
        ⟨2 * κ₀ - 2 - k, by lia, by lia⟩
      have := (coeff_pPoly_re hp (j := m + 1) (by lia)).2 (by lia)
      rw [hC] at this
      have := ih (by lia)
      rw [hm] at this
      rw [hm']
      linarith
  rcases lt_or_ge n κ₀ with h | h
  · exact hleft n h
  rcases le_or_gt n (2 * κ₀ - 1) with h' | h'
  · simpa [show 2 * κ₀ - 1 - (2 * κ₀ - 1 - n) = n by lia] using hright (2 * κ₀ - 1 - n) (by lia)
  · rw [coeff_eq_zero_of_natDegree_lt (by lia)]; simp

set_option doc.verso true in
/-- *Nonnegativity of the coefficients*: $`\mu_m \ge 0` for every $`m`. This is the sign assertion
of Lemma 4.3(3) of the manuscript, which cites (11) and Lemma 3.6 of Bachoc–Pêcher–Thiéry; the
proof follows theirs. -/
lemma mu_nonneg (hp : QuotParams N₀ κ₀ t) (m : ℤ) : 0 ≤ mu N₀ κ₀ t m := by
  rcases le_or_gt (κ₀ : ℤ) |m| with hm | hm
  · rw [mu_eq_zero hm]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = m + (κ₀ - 1) :=
    ⟨(m + (κ₀ - 1)).toNat, Int.toNat_of_nonneg (by grind [abs_lt])⟩
  rw [mu, show m = n - (κ₀ - 1) by lia, ← coeff_rPoly hp.one_le]
  exact div_nonneg (coeff_rPoly_re_nonneg hp n) (scale_pos hp).le

end BPT

end SignUncertainty.UniformMinus
