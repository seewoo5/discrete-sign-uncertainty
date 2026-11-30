module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Fourier.PoissonSummation
public import ForMathlib.Analysis.Fourier.AddCircle
public import ForMathlib.Analysis.Fourier.FourierTransform

/-!
# Uncertainty principles for the Fourier transform

A nonzero function and its Fourier transform cannot both have compact support. We prove this for
continuous functions `f : ℝ → ℂ`.

The proof uses Poisson summation. Suppose that `f` vanishes for `|x| ≥ X` and `𝓕 f` vanishes for
`|ξ| ≥ X`, and choose `T > 2 X`. The dilation `F = f (T ·)` vanishes for `|y| ≥ X / T`, where
`X / T < 1 / 2`, and `𝓕 F k = |T⁻¹| • 𝓕 f (k / T)` vanishes for `|k| ≥ T X`. By Poisson summation
the periodization `y ↦ ∑' n : ℤ, F (y + n)` is the trigonometric polynomial
`y ↦ ∑ k ∈ Finset.Icc (-N) N, 𝓕 F k * fourier k (y : UnitAddCircle)` for `N > T X`. It vanishes
near `y = 1 / 2`, so by the identity theorem it vanishes everywhere. On `(-1 / 2, 1 / 2)` the
periodization is `F`, hence `f = 0`.

Upstream target: new file `Mathlib/Analysis/Fourier/UncertaintyPrinciple.lean`.

## Main results

* `HasCompactSupport.eq_zero_of_hasCompactSupport_fourier`: if a continuous `f : ℝ → ℂ` and its
  Fourier transform `𝓕 f` both have compact support, then `f = 0`.
-/

public section

open Filter MeasureTheory Topology

open scoped FourierTransform Real

/-- A function on `ℝ` vanishing for `|x| ≥ R` is `O(|x| ^ (-2))` at infinity. -/
private theorem isBigO_rpow_of_forall_le_abs {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {R : ℝ} (hg : ∀ x, R ≤ |x| → g x = 0) : g =O[cocompact ℝ] fun x ↦ |x| ^ (-2 : ℝ) :=
  EventuallyEq.trans_isBigO ((tendsto_norm_cocompact_atTop.eventually_ge_atTop R).mono hg)
    (Asymptotics.isBigO_zero _ _)

/-- A continuous `f : ℝ → ℂ` with `f x = 0` for `|x| ≥ X` and `𝓕 f ξ = 0` for `|ξ| ≥ X` is zero. -/
private theorem eq_zero_of_forall_le_abs {f : ℝ → ℂ} (hc : Continuous f) {X : ℝ}
    (hf : ∀ x, X ≤ |x| → f x = 0) (hF : ∀ ξ, X ≤ |ξ| → 𝓕 f ξ = 0) (x : ℝ) : f x = 0 := by
  refine (le_or_gt X |x|).elim (hf x) fun hx ↦ ?_
  obtain ⟨T, hT2⟩ := exists_gt (2 * X)
  have hT : 0 < T := by linarith [abs_nonneg x]
  have hXT : X / T < 1 / 2 := by rw [div_lt_iff₀ hT]; linarith
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℂ, F = fun y ↦ f (T * y) := ⟨_, rfl⟩
  have hFz : ∀ y, X / T ≤ |y| → F y = 0 := fun y hy ↦ by
    rw [hFdef]
    exact hf (T * y) (by rwa [abs_mul, abs_of_pos hT, ← div_le_iff₀' hT])
  have hFFz : ∀ w, T * X ≤ |w| → 𝓕 F w = 0 := fun w hw ↦ by
    rw [hFdef, Real.fourier_comp_mul_left f hT.ne']
    exact smul_eq_zero_of_right _ (hF _ (by rwa [abs_div, abs_of_pos hT, le_div_iff₀' hT]))
  obtain ⟨N, hN⟩ := exists_nat_gt (T * X)
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ → ℂ,
      p = fun y : ℝ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, 𝓕 F k * fourier k (y : UnitAddCircle) :=
    ⟨_, rfl⟩
  have hPS : ∀ y, ∑' n : ℤ, F (y + n) = p y := fun y ↦ by
    rw [Real.tsum_eq_tsum_fourier_of_rpow_decay (by rw [hFdef]; fun_prop) one_lt_two
      (isBigO_rpow_of_forall_le_abs hFz) (isBigO_rpow_of_forall_le_abs hFFz), hpdef]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc, ← abs_le, not_le] at hk
    rw [hFFz k (hN.le.trans (by exact_mod_cast hk.le)), zero_mul]
  have hp_half : p =ᶠ[𝓝 (1 / 2 : ℝ)] 0 := by
    filter_upwards [Ioo_mem_nhds hXT (by linarith : 1 / 2 < 1 - X / T)] with y ⟨hy₁, hy₂⟩
    refine (hPS y).symm.trans ((tsum_congr fun n ↦ hFz _ ?_).trans tsum_zero)
    rcases le_or_gt 0 n with hn | hn
    · exact le_trans (by linarith [(Int.cast_nonneg hn : (0 : ℝ) ≤ n)]) (le_abs_self _)
    · exact le_trans (by linarith [(Int.cast_le_neg_one_of_neg hn : (n : ℝ) ≤ -1)])
        (neg_le_abs _)
  have hp0 : p = 0 := AnalyticOnNhd.eq_of_eventuallyEq
    (hpdef ▸ analyticOnNhd_sum_fourier 1 _ _) analyticOnNhd_const hp_half
  have h0 := (hPS (x / T)).trans (congrFun hp0 _)
  rw [tsum_eq_single 0 fun n hn ↦ hFz _ ?_] at h0
  · simpa [hFdef, mul_div_cancel₀ x hT.ne'] using h0
  · have : |x / T| < X / T := by
      rw [abs_div, abs_of_pos hT]
      exact div_lt_div_of_pos_right hx hT
    linarith [abs_add' (n : ℝ) (x / T),
      (by exact_mod_cast Int.one_le_abs hn : (1 : ℝ) ≤ |(n : ℝ)|)]

/-- **Uncertainty principle**: if a continuous function `f : ℝ → ℂ` and its Fourier transform
`𝓕 f` both have compact support, then `f = 0`. -/
theorem HasCompactSupport.eq_zero_of_hasCompactSupport_fourier {f : ℝ → ℂ}
    (hf : HasCompactSupport f) (hc : Continuous f) (hF : HasCompactSupport (𝓕 f)) : f = 0 := by
  obtain ⟨R₁, -, h₁⟩ := hf.exists_pos_le_norm
  obtain ⟨R₂, -, h₂⟩ := hF.exists_pos_le_norm
  funext x
  exact eq_zero_of_forall_le_abs hc (X := max R₁ R₂)
    (fun y hy ↦ h₁ y ((le_max_left _ _).trans hy)) (fun ξ hξ ↦ h₂ ξ ((le_max_right _ _).trans hξ)) x
