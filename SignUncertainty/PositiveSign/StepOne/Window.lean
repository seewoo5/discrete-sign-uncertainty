import SignUncertainty.Defs
/-!
# A numerical bound for the window integral

For `1/4 ≤ r ≤ 0.595`, the function `Φ(r) = ∫_{1/4}^{r} 2 ∫_{r-1/4}^{r} (1 - cos(2πxy)) dy dx`
of (2.9) of Gonçalves–Oliveira e Silva–Ramos 2021 is at most `0.121` (numerically
`Φ(0.595) ≈ 0.12067`). That paper writes the inner integral in closed form,
`2 ∫_{r-1/4}^{r} (1 - cos(2πxy)) dy = 1/2 + (sin(2π(r - 1/4)x) - sin(2πrx))/(πx)`, and uses this
bound in Step 1 of its §2.1 to show `σ(f) < 0.121`.

The proof bounds `1 - cos t` by its Taylor polynomial of degree `6`, slides the window
`[r - 1/4, r]` to `[69/200, 119/200]`, and integrates the resulting polynomial exactly, using
`3.1415 < π < 3.1416`.

## Reference

* F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos, *On regularity and mass concentration
  phenomena for the sign uncertainty principle*, J. Geom. Anal. 31 (2021), arXiv:2003.10765v2.
-/

open MeasureTheory Real
open Informal

namespace SignUncertainty

/-! ### Taylor bounds for `cos` and `sin` on `[0, ∞)` -/

/-- `cos t ≤ 1 - t²/2 + t⁴/24` for `t ≥ 0`. -/
private lemma cos_le_quartic {t : ℝ} (ht : 0 ≤ t) : cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  nlinarith [mul_div_cancel₀ t two_ne_zero ▸ cos_two_mul_eq_one_sub (t / 2),
    sq_nonneg (sin (t / 2) - t / 2), sin_ge_sub_cube (div_nonneg ht zero_le_two)]

/-- `sin t ≤ t - t³/6 + t⁵/120` for `t ≥ 0`. -/
private lemma sin_le_quintic {t : ℝ} (ht : 0 ≤ t) : sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have := monotoneOn_of_deriv_nonneg (f := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - sin s)
    (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ by
      simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_id'', deriv_div_const,
        deriv_fun_pow, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one, Real.deriv_sin, sub_nonneg]
      linarith [cos_le_quartic (interior_subset hs)]
  simpa using this Set.self_mem_Ici ht ht

/-- `1 - cos t ≤ t²/2 - t⁴/24 + t⁶/720` for `t ≥ 0`. -/
private lemma one_sub_cos_le_sextic {t : ℝ} (ht : 0 ≤ t) :
    1 - cos t ≤ t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720 := by
  have := monotoneOn_of_deriv_nonneg (f := fun s ↦ s ^ 2 / 2 - s ^ 4 / 24 + s ^ 6 / 720 + cos s)
    (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ by
      simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const, deriv_fun_pow,
        Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, deriv_cos',
        le_add_neg_iff_add_le, zero_add]
      linarith [sin_le_quintic (interior_subset hs)]
  simpa using this Set.self_mem_Ici ht ht

/-! ### The inner integral

For `1/4 ≤ x ≤ r ≤ 119/200`, sliding the window `[r - 1/4, r]` to `[69/200, 119/200]` can only
increase `∫ (1 - cos(2πxy)) dy`, because `y ↦ 1 - cos(2πxy)` is increasing while `2πxy ≤ π`.
On the fixed window the sextic Taylor bound gives an explicit polynomial in `x`. -/

/-- The polynomial majorant of the inner integral: `∫_{69/200}^{119/200} p(2πxu) du` with
`p(t) = t²/2 - t⁴/24 + t⁶/720`. The rational constants are
`((119/200)^(2k+1) - (69/200)^(2k+1)) / (2k+1)` for `k = 1, 2, 3`. -/
private noncomputable def windowMajorant (x : ℝ) : ℝ :=
  (2 * π * x) ^ 2 / 2 * (27133 / 480000) - (2 * π * x) ^ 4 / 24 * (89198021 / 6400000000) +
    (2 * π * x) ^ 6 / 720 * (6609703770517 / 1792000000000000)

/-- For `1/4 ≤ x ≤ r ≤ 119/200`, the inner integral is at most `windowMajorant x`. -/
private lemma integral_one_sub_cos_le_windowMajorant {r x : ℝ} (hr : r ≤ 119 / 200)
    (hx1 : 1 / 4 ≤ x) (hxr : x ≤ r) :
    ∫ y in (r - 1 / 4)..r, (1 - cos (2 * π * x * y)) ≤ windowMajorant x := by
  have hmaj : ∫ u in (69 / 200 : ℝ)..119 / 200, ((2 * π * x * u) ^ 2 / 2 -
      (2 * π * x * u) ^ 4 / 24 + (2 * π * x * u) ^ 6 / 720) = windowMajorant x := by
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [windowMajorant, mul_pow,
      intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, integral_pow]
    ring
  obtain ⟨d, rfl⟩ : ∃ d, r = 119 / 200 - d := ⟨119 / 200 - r, by ring⟩
  rw [← hmaj, show (119 / 200 : ℝ) - d - 1 / 4 = 69 / 200 - d by ring,
    ← intervalIntegral.integral_comp_sub_right]
  refine intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable
    (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun u ⟨hu1, hu2⟩ ↦ ?_
  have hxu : x * u ≤ 1 / 2 := by nlinarith
  exact (sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) (by linarith))
    (by nlinarith [pi_pos]) (by gcongr; linarith)) 1).trans (one_sub_cos_le_sextic (by positivity))

set_option doc.verso true in
/-- *The bound on $`\Phi` after (2.9) of Gonçalves–Oliveira e Silva–Ramos 2021*: for
$`1/4 \le r \le 119/200`,
$`\Phi(r) = \int_{1/4}^{r} 2 \int_{r-1/4}^{r} (1 - \cos 2\pi x y)\,dy\,dx \le 0.121`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.window" (autoDeps := true)]
theorem window_integral_le {r : ℝ} (h1 : 1 / 4 ≤ r) (h2 : r ≤ 119 / 200) :
    ∫ x in (1 / 4 : ℝ)..r, 2 * ∫ y in (r - 1 / 4)..r, (1 - cos (2 * π * x * y)) ≤
      121 / 1000 := by
  have hc : Continuous fun x ↦ 2 * windowMajorant x := by fun_prop [windowMajorant]
  calc _ ≤ ∫ x in (1 / 4 : ℝ)..r, 2 * windowMajorant x :=
        intervalIntegral.integral_mono_on h1 (Continuous.intervalIntegrable (by fun_prop) _ _)
          (hc.intervalIntegrable _ _) fun x hx ↦ mul_le_mul_of_nonneg_left
            (integral_one_sub_cos_le_windowMajorant h2 hx.1 hx.2) zero_le_two
    _ ≤ ∫ x in (1 / 4 : ℝ)..119 / 200, 2 * windowMajorant x := by
        refine intervalIntegral.integral_mono_interval le_rfl h1 h2
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ mul_nonneg zero_le_two ?_)
          (hc.intervalIntegrable _ _)
        have hx0 : 0 ≤ x := by linarith [hx.1]
        nlinarith [windowMajorant.eq_1 x, sq_nonneg ((2 * π * x) ^ 3), pow_le_pow_left₀
          (mul_nonneg pi_nonneg hx0) (mul_le_mul pi_le_four hx.2 hx0 zero_le_four) 2]
    _ ≤ 121 / 1000 := by
        simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [windowMajorant,
          mul_pow, intervalIntegral.integral_add, intervalIntegral.integral_sub,
          intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_mul_const, integral_pow]
        linarith [pow_le_pow_left₀ pi_nonneg pi_lt_d4.le 2,
          pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 4, pow_le_pow_left₀ pi_nonneg pi_lt_d4.le 6]

end SignUncertainty
