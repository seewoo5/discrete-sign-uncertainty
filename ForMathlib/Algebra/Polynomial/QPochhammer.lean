module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The polynomial `∏_{j=1}^{d} (1 - ζ^j X)`

For an element `ζ` of a commutative ring, `qPochhammer ζ d = ∏_{j=1}^{d} (1 - ζ^j X)`, the
`q`-Pochhammer symbol `(ζ X; ζ)_d` as a polynomial in `X`. Substituting `ζ X` for `X` shifts the
factors by one, which gives the functional equation
`(1 - ζ X) Q(ζ X) = (1 - ζ^{d+1} X) Q(X)` and the first-order recurrence
`(ζ^{m+1} - 1) Q_{m+1} = (ζ^{m+1} - ζ^{d+1}) Q_m` for the coefficients. When `ζ` is a primitive
`N`-th root of unity in a field and `d < N`, this determines the coefficients as explicit products
(the `q`-binomial theorem). If `ζη = 1`, reversing the coefficients of `qPochhammer ζ d` gives
`qPochhammer η d` up to the constant `∏_{j=1}^{d} (-ζ^j)`.

Upstream target: a new file `Mathlib/Algebra/Polynomial/QPochhammer.lean`.

## Main results

* `Polynomial.eval_qPochhammer`, `Polynomial.natDegree_qPochhammer_le`,
  `Polynomial.coeff_qPochhammer_zero`, `Polynomial.coeff_qPochhammer_eq_zero`
* `Polynomial.map_qPochhammer`
* `Polynomial.qPochhammer_mul_comp`: the functional equation.
* `Polynomial.coeff_qPochhammer_succ`: the coefficient recurrence.
* `Polynomial.reflect_qPochhammer`: the reversed polynomial.
-/

public section

open Finset

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `qPochhammer ζ d = ∏_{j=1}^{d} (1 - ζ^j X)`. -/
noncomputable def qPochhammer (ζ : R) (d : ℕ) : R[X] :=
  ∏ j ∈ range d, (1 - C (ζ ^ (j + 1)) * X)

/-- Evaluation of `qPochhammer ζ d` at `z`. -/
theorem eval_qPochhammer (ζ : R) (d : ℕ) (z : R) :
    (qPochhammer ζ d).eval z = ∏ j ∈ range d, (1 - ζ ^ (j + 1) * z) := by
  simp [qPochhammer, eval_prod]

/-- `qPochhammer ζ d` has degree at most `d`. -/
theorem natDegree_qPochhammer_le (ζ : R) (d : ℕ) : (qPochhammer ζ d).natDegree ≤ d := by
  induction d with
  | zero => simp [qPochhammer]
  | succ d ih =>
    rw [qPochhammer, prod_range_succ]
    refine natDegree_mul_le.trans (add_le_add ih ?_)
    exact natDegree_sub_le_of_le natDegree_one.le ((natDegree_C_mul_le _ _).trans natDegree_X_le)

/-- The constant coefficient of `qPochhammer ζ d` is `1`. -/
theorem coeff_qPochhammer_zero (ζ : R) (d : ℕ) : (qPochhammer ζ d).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero, eval_qPochhammer]

/-- The coefficients of `qPochhammer ζ d` vanish above degree `d`. -/
theorem coeff_qPochhammer_eq_zero (ζ : R) {d m : ℕ} (h : d < m) :
    (qPochhammer ζ d).coeff m = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_qPochhammer_le ζ d).trans_lt h)

/-- `qPochhammer` commutes with ring homomorphisms. -/
theorem map_qPochhammer (f : R →+* S) (ζ : R) (d : ℕ) :
    (qPochhammer ζ d).map f = qPochhammer (f ζ) d := by
  simp [qPochhammer, Polynomial.map_prod]

/-- The functional equation `(1 - ζ X) Q(ζ X) = (1 - ζ^{d+1} X) Q(X)` for `Q = qPochhammer ζ d`. -/
theorem qPochhammer_mul_comp (ζ : R) (d : ℕ) :
    (1 - C ζ * X) * (qPochhammer ζ d).comp (C ζ * X) =
      (1 - C (ζ ^ (d + 1)) * X) * qPochhammer ζ d := by
  rw [mul_comm (1 - C (ζ ^ (d + 1)) * X), qPochhammer, ← prod_range_succ, prod_range_succ',
    prod_comp, mul_comm]
  simp [pow_succ, mul_assoc]

/-- The coefficient recurrence `(ζ^{m+1} - 1) Q_{m+1} = (ζ^{m+1} - ζ^{d+1}) Q_m` for the coefficients
`Q_m` of `qPochhammer ζ d`. -/
theorem coeff_qPochhammer_succ (ζ : R) (d m : ℕ) :
    (ζ ^ (m + 1) - 1) * (qPochhammer ζ d).coeff (m + 1) =
      (ζ ^ (m + 1) - ζ ^ (d + 1)) * (qPochhammer ζ d).coeff m := by
  have h := congrArg (·.coeff (m + 1)) (qPochhammer_mul_comp ζ d)
  simp only [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul,
    comp_C_mul_X_coeff] at h
  grind

/-- Reversal: if `ζη = 1`, then `X^d Q(1/X) = ∏_{j=1}^{d} (-ζ^j) · qPochhammer η d` for
`Q = qPochhammer ζ d`, since `X - ζ^j = -ζ^j (1 - η^j X)`. -/
theorem reflect_qPochhammer {ζ η : R} (h : ζ * η = 1) (d : ℕ) :
    reflect d (qPochhammer ζ d) = C (∏ j ∈ range d, -ζ ^ (j + 1)) * qPochhammer η d := by
  induction d with
  | zero => simp [qPochhammer]
  | succ d ih =>
    have hs (ξ : R) : qPochhammer ξ (d + 1) = qPochhammer ξ d * (1 - C (ξ ^ (d + 1)) * X) :=
      prod_range_succ _ _
    have h1 : (1 - C (ζ ^ (d + 1)) * X).natDegree ≤ 1 :=
      natDegree_sub_le_of_le natDegree_one.le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    have hC : C (ζ ^ (d + 1)) * C (η ^ (d + 1)) = 1 := by rw [← C_mul, ← mul_pow, h, one_pow, C_1]
    have h2 : reflect 1 (1 - C (ζ ^ (d + 1)) * X) =
        C (-ζ ^ (d + 1)) * (1 - C (η ^ (d + 1)) * X) := by
      rw [reflect_sub, ← C_1, reflect_C, ← pow_one X, reflect_C_mul_X_pow]
      simp only [revAt_le le_rfl, Nat.sub_self, pow_zero, mul_one, pow_one, C_1, C_neg]
      grind
    rw [hs, reflect_mul _ _ (natDegree_qPochhammer_le ζ d) h1, ih, h2, prod_range_succ, C_mul, hs]
    ac_rfl

end Polynomial
