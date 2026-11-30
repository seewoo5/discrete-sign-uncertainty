module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-!
# Steffensen's inequality

Let `f : ℝ → ℝ` be monotone on `[a, b]`, and let `g : ℝ → ℝ` be integrable with `0 ≤ g ≤ 1` on
`[a, b]` and mass `m = ∫ x in a..b, g x`. Steffensen's inequality says that the weighted integral
`∫ x in a..b, f x * g x` lies between the integrals of `f` over the leftmost and the rightmost
subintervals of `[a, b]` of length `m`:
`∫ x in a..(a + m), f x ≤ ∫ x in a..b, f x * g x ≤ ∫ x in (b - m)..b, f x`.
For antitone `f` (the classical statement) the two bounds are exchanged. This is the
one-dimensional monotone case of the bathtub principle: among the functions `0 ≤ g ≤ 1` of mass
`m`, the weighted integral is extremal for the indicator functions of the two end intervals.

The proof compares `f` with its value `f c` at the endpoint `c` of the extremal interval: on one
side of `c` one has `f ≤ f c`, on the other side `f c ≤ f`, and the mass balance
`∫ g = m` turns the two pointwise estimates into the inequality.

Upstream target: `Mathlib/MeasureTheory/Integral/IntervalIntegral/MeanValue.lean`, as a new
section `Steffensen` after section `Second`. That file already treats `∫ x in a..b, f x * g x` for
a monotone weight `f` (the second mean value theorem), and its public import
`Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic` provides everything used here; its module
docstring would mention Steffensen's inequality.

## Main results

* `intervalIntegral_mul_le_intervalIntegral_of_monotoneOn`:
  `∫ x in a..b, f x * g x ≤ ∫ x in (b - m)..b, f x` for monotone `f`.
* `intervalIntegral_le_intervalIntegral_mul_of_monotoneOn`:
  `∫ x in a..(a + m), f x ≤ ∫ x in a..b, f x * g x` for monotone `f`.
* `intervalIntegral_le_integral_Ioi_mul_of_monotoneOn`: the lower bound on a half-line,
  `∫ x in a..(a + m), f x ≤ ∫ x in Ioi a, f x * g x`.
* `intervalIntegral_le_intervalIntegral_mul_of_antitoneOn`,
  `intervalIntegral_mul_le_intervalIntegral_of_antitoneOn`,
  `integral_Ioi_mul_le_intervalIntegral_of_antitoneOn`: the versions for antitone `f`.

## References

* J. F. Steffensen, *On certain inequalities between mean values, and their application to
  actuarial problems*, Skandinavisk Aktuarietidskrift (1918).
* E. H. Lieb, M. Loss, *Analysis*, 2nd edition, Theorem 1.14 (bathtub principle).

## Tags

Steffensen's inequality, bathtub principle, interval integral
-/

public section

open MeasureTheory Set

variable {a b m : ℝ} {f g : ℝ → ℝ}

section Steffensen

/-- Core of the lower estimates. On `[a, c]`, where `g ≤ 1` and `f ≤ f c`, one has
`f ≤ f * g + f c * (1 - g)` pointwise; integrating and using the mass balance
`∫ x in a..c, g x + H = c - a` reduces the estimate to the bound `f c * H ≤ A` for the part to
the right of `c`. -/
private lemma lower_core {c A H : ℝ} (hac : a ≤ c) (hg₁ : ∀ x ∈ Ioo a c, g x ≤ 1)
    (hf : ∀ x ∈ Ioo a c, f x ≤ f c) (hgi : IntervalIntegrable g volume a c)
    (hfi : IntervalIntegrable f volume a c)
    (hfgi : IntervalIntegrable (fun x ↦ f x * g x) volume a c) (hA : f c * H ≤ A)
    (hmass : (∫ x in a..c, g x) + H = c - a) :
    ∫ x in a..c, f x ≤ (∫ x in a..c, f x * g x) + A := by
  have hL : ∫ x in a..c, f x - f x * g x ≤ ∫ x in a..c, f c * (1 - g x) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hac (hfi.sub hfgi)
      ((intervalIntegrable_const.sub hgi).const_mul _) fun x hx ↦ by
        nlinarith [hg₁ x hx, hf x hx]
  rw [intervalIntegral.integral_sub hfi hfgi, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hgi, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] at hL
  linear_combination hL + hA - f c * hmass

/-- Core of the upper estimate. On `[c, b]`, where `g ≤ 1` and `f c ≤ f`, one has
`f * g + f c * (1 - g) ≤ f` pointwise; integrating and using the mass balance
`H + ∫ x in c..b, g x = b - c` reduces the estimate to the bound `A ≤ f c * H` for the part to
the left of `c`. -/
private lemma upper_core {c A H : ℝ} (hcb : c ≤ b) (hg₁ : ∀ x ∈ Ioo c b, g x ≤ 1)
    (hf : ∀ x ∈ Ioo c b, f c ≤ f x) (hgi : IntervalIntegrable g volume c b)
    (hfi : IntervalIntegrable f volume c b)
    (hfgi : IntervalIntegrable (fun x ↦ f x * g x) volume c b) (hA : A ≤ f c * H)
    (hmass : H + ∫ x in c..b, g x = b - c) :
    A + ∫ x in c..b, f x * g x ≤ ∫ x in c..b, f x := by
  have hR : ∫ x in c..b, f c * (1 - g x) ≤ ∫ x in c..b, f x - f x * g x :=
    intervalIntegral.integral_mono_on_of_le_Ioo hcb
      ((intervalIntegrable_const.sub hgi).const_mul _) (hfi.sub hfgi) fun x hx ↦ by
        nlinarith [hg₁ x hx, hf x hx]
  rw [intervalIntegral.integral_sub hfi hfgi, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hgi, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] at hR
  linear_combination hR + hA + f c * hmass

/-- The mass of a function `0 ≤ g ≤ 1` on `[a, b]` lies in `[0, b - a]`. -/
private lemma mass_mem_Icc (hab : a ≤ b) (hg₀ : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hg₁ : ∀ x ∈ Icc a b, g x ≤ 1) (hg : IntervalIntegrable g volume a b)
    (hm : ∫ x in a..b, g x = m) : 0 ≤ m ∧ m ≤ b - a :=
  hm ▸ ⟨intervalIntegral.integral_nonneg hab hg₀,
    (intervalIntegral.integral_mono_on hab hg intervalIntegrable_const hg₁).trans_eq (by simp)⟩

/-- The product of a function that is monotone on `[a, b]` with an interval integrable function is
interval integrable. -/
private lemma intervalIntegrable_mul_of_monotoneOn (hab : a ≤ b) (hf : MonotoneOn f (Icc a b))
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
  intervalIntegrable_iff.2 <| hg.def'.mul_of_top_right <|
    (hf.memLp_isCompact isCompact_Icc).mono_measure <|
      Measure.restrict_mono_set volume (uIcc_of_le hab ▸ uIoc_subset_uIcc)

/-- **Steffensen's inequality**, upper bound for a monotone weight (bathtub principle): if
`0 ≤ g ≤ 1` on `[a, b]` with mass `m = ∫ x in a..b, g x` and `f` is monotone on `[a, b]`, then
`∫ x in a..b, f x * g x` is at most the integral of `f` over the rightmost interval
`[b - m, b]`. -/
theorem intervalIntegral_mul_le_intervalIntegral_of_monotoneOn (hab : a ≤ b)
    (hg₀ : ∀ x ∈ Icc a b, 0 ≤ g x) (hg₁ : ∀ x ∈ Icc a b, g x ≤ 1)
    (hg : IntervalIntegrable g volume a b) (hm : ∫ x in a..b, g x = m)
    (hf : MonotoneOn f (Icc a b)) :
    ∫ x in a..b, f x * g x ≤ ∫ x in (b - m)..b, f x := by
  have hc : b - m ∈ Icc a b := by grind [mass_mem_Icc hab hg₀ hg₁ hg hm]
  have hfg := intervalIntegrable_mul_of_monotoneOn hab hf hg
  have hfi : IntervalIntegrable f volume a b :=
    (hf.mono (uIcc_of_le hab).subset).intervalIntegrable
  have hs₁ := uIcc_subset_uIcc_left (Icc_subset_uIcc hc)
  have hs₂ := uIcc_subset_uIcc_right (Icc_subset_uIcc hc)
  have hL : ∫ x in a..(b - m), f x * g x ≤ f (b - m) * ∫ x in a..(b - m), g x :=
    intervalIntegral.integral_const_mul _ g ▸ intervalIntegral.integral_mono_on hc.1
      (hfg.mono_set hs₁) ((hg.mono_set hs₁).const_mul _) fun x hx ↦ mul_le_mul_of_nonneg_right
        (hf ⟨hx.1, hx.2.trans hc.2⟩ hc hx.2) (hg₀ x ⟨hx.1, hx.2.trans hc.2⟩)
  refine (intervalIntegral.integral_add_adjacent_intervals (hfg.mono_set hs₁)
    (hfg.mono_set hs₂)).ge.trans (upper_core hc.2 (fun x hx ↦ hg₁ x ⟨hc.1.trans hx.1.le, hx.2.le⟩)
    (fun x hx ↦ hf hc ⟨hc.1.trans hx.1.le, hx.2.le⟩ hx.1.le) (hg.mono_set hs₂) (hfi.mono_set hs₂)
    (hfg.mono_set hs₂) hL ?_)
  linarith [intervalIntegral.integral_add_adjacent_intervals (hg.mono_set hs₁) (hg.mono_set hs₂)]

/-- **Steffensen's inequality**, lower bound for a monotone weight (bathtub principle): if
`0 ≤ g ≤ 1` on `[a, b]` with mass `m = ∫ x in a..b, g x` and `f` is monotone on `[a, b]`, then
`∫ x in a..b, f x * g x` is at least the integral of `f` over the leftmost interval
`[a, a + m]`. -/
theorem intervalIntegral_le_intervalIntegral_mul_of_monotoneOn (hab : a ≤ b)
    (hg₀ : ∀ x ∈ Icc a b, 0 ≤ g x) (hg₁ : ∀ x ∈ Icc a b, g x ≤ 1)
    (hg : IntervalIntegrable g volume a b) (hm : ∫ x in a..b, g x = m)
    (hf : MonotoneOn f (Icc a b)) :
    ∫ x in a..(a + m), f x ≤ ∫ x in a..b, f x * g x := by
  have hc : a + m ∈ Icc a b := by grind [mass_mem_Icc hab hg₀ hg₁ hg hm]
  have hfg := intervalIntegrable_mul_of_monotoneOn hab hf hg
  have hfi : IntervalIntegrable f volume a b :=
    (hf.mono (uIcc_of_le hab).subset).intervalIntegrable
  have hs₁ := uIcc_subset_uIcc_left (Icc_subset_uIcc hc)
  have hs₂ := uIcc_subset_uIcc_right (Icc_subset_uIcc hc)
  have hR : f (a + m) * ∫ x in (a + m)..b, g x ≤ ∫ x in (a + m)..b, f x * g x :=
    intervalIntegral.integral_const_mul _ g ▸ intervalIntegral.integral_mono_on hc.2
      ((hg.mono_set hs₂).const_mul _) (hfg.mono_set hs₂) fun x hx ↦ mul_le_mul_of_nonneg_right
        (hf hc ⟨hc.1.trans hx.1, hx.2⟩ hx.1) (hg₀ x ⟨hc.1.trans hx.1, hx.2⟩)
  refine (lower_core hc.1 (fun x hx ↦ hg₁ x ⟨hx.1.le, hx.2.le.trans hc.2⟩)
    (fun x hx ↦ hf ⟨hx.1.le, hx.2.le.trans hc.2⟩ hc hx.2.le) (hg.mono_set hs₁)
    (hfi.mono_set hs₁) (hfg.mono_set hs₁) hR ?_).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals (hfg.mono_set hs₁) (hfg.mono_set hs₂))
  linarith [intervalIntegral.integral_add_adjacent_intervals (hg.mono_set hs₁) (hg.mono_set hs₂)]

/-- **Steffensen's inequality** on a half-line, lower bound for a monotone weight (bathtub
principle): if `0 ≤ g ≤ 1` on `(a, ∞)` with mass `m = ∫ x in Ioi a, g x` and `f` is monotone on
`[a, ∞)` with `f * g` integrable on `(a, ∞)`, then `∫ x in Ioi a, f x * g x` is at least the
integral of `f` over `[a, a + m]`. -/
theorem intervalIntegral_le_integral_Ioi_mul_of_monotoneOn (hg₀ : ∀ x ∈ Ioi a, 0 ≤ g x)
    (hg₁ : ∀ x ∈ Ioi a, g x ≤ 1) (hg : IntegrableOn g (Ioi a)) (hm : ∫ x in Ioi a, g x = m)
    (hf : MonotoneOn f (Ici a)) (hfg : IntegrableOn (fun x ↦ f x * g x) (Ioi a)) :
    ∫ x in a..(a + m), f x ≤ ∫ x in Ioi a, f x * g x := by
  have hc : a ≤ a + m := le_add_of_nonneg_right <| hm ▸ setIntegral_nonneg measurableSet_Ioi hg₀
  have hs := Ioi_subset_Ioi hc
  have hR : f (a + m) * ∫ x in Ioi (a + m), g x ≤ ∫ x in Ioi (a + m), f x * g x :=
    integral_const_mul _ g ▸ setIntegral_mono_on ((hg.mono_set hs).const_mul _) (hfg.mono_set hs)
      measurableSet_Ioi fun x hx ↦ mul_le_mul_of_nonneg_right (hf hc (hc.trans hx.le) hx.le)
        (hg₀ x (hs hx))
  refine (lower_core hc (fun x hx ↦ hg₁ x hx.1) (fun x hx ↦ hf hx.1.le hc hx.2.le)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc).2 (hg.mono_set Ioc_subset_Ioi_self))
    (hf.mono ((uIcc_of_le hc).trans_subset Icc_subset_Ici_self)).intervalIntegrable
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc).2 (hfg.mono_set Ioc_subset_Ioi_self)) hR
    ?_).trans_eq (intervalIntegral.integral_interval_add_Ioi hfg (hfg.mono_set hs))
  linarith [intervalIntegral.integral_interval_add_Ioi hg (hg.mono_set hs)]

/-- **Steffensen's inequality**, lower bound for an antitone weight: if `0 ≤ g ≤ 1` on `[a, b]`
with mass `m = ∫ x in a..b, g x` and `f` is antitone on `[a, b]`, then `∫ x in a..b, f x * g x`
is at least the integral of `f` over the rightmost interval `[b - m, b]`. -/
theorem intervalIntegral_le_intervalIntegral_mul_of_antitoneOn (hab : a ≤ b)
    (hg₀ : ∀ x ∈ Icc a b, 0 ≤ g x) (hg₁ : ∀ x ∈ Icc a b, g x ≤ 1)
    (hg : IntervalIntegrable g volume a b) (hm : ∫ x in a..b, g x = m)
    (hf : AntitoneOn f (Icc a b)) :
    ∫ x in (b - m)..b, f x ≤ ∫ x in a..b, f x * g x := by
  simpa [intervalIntegral.integral_neg] using
    intervalIntegral_mul_le_intervalIntegral_of_monotoneOn hab hg₀ hg₁ hg hm hf.neg

/-- **Steffensen's inequality**, upper bound for an antitone weight: if `0 ≤ g ≤ 1` on `[a, b]`
with mass `m = ∫ x in a..b, g x` and `f` is antitone on `[a, b]`, then `∫ x in a..b, f x * g x`
is at most the integral of `f` over the leftmost interval `[a, a + m]`. -/
theorem intervalIntegral_mul_le_intervalIntegral_of_antitoneOn (hab : a ≤ b)
    (hg₀ : ∀ x ∈ Icc a b, 0 ≤ g x) (hg₁ : ∀ x ∈ Icc a b, g x ≤ 1)
    (hg : IntervalIntegrable g volume a b) (hm : ∫ x in a..b, g x = m)
    (hf : AntitoneOn f (Icc a b)) :
    ∫ x in a..b, f x * g x ≤ ∫ x in a..(a + m), f x := by
  simpa [intervalIntegral.integral_neg] using
    intervalIntegral_le_intervalIntegral_mul_of_monotoneOn hab hg₀ hg₁ hg hm hf.neg

/-- **Steffensen's inequality** on a half-line, upper bound for an antitone weight: if
`0 ≤ g ≤ 1` on `(a, ∞)` with mass `m = ∫ x in Ioi a, g x` and `f` is antitone on `[a, ∞)` with
`f * g` integrable on `(a, ∞)`, then `∫ x in Ioi a, f x * g x` is at most the integral of `f`
over `[a, a + m]`. -/
theorem integral_Ioi_mul_le_intervalIntegral_of_antitoneOn (hg₀ : ∀ x ∈ Ioi a, 0 ≤ g x)
    (hg₁ : ∀ x ∈ Ioi a, g x ≤ 1) (hg : IntegrableOn g (Ioi a)) (hm : ∫ x in Ioi a, g x = m)
    (hf : AntitoneOn f (Ici a)) (hfg : IntegrableOn (fun x ↦ f x * g x) (Ioi a)) :
    ∫ x in Ioi a, f x * g x ≤ ∫ x in a..(a + m), f x := by
  simpa [intervalIntegral.integral_neg, integral_neg] using
    intervalIntegral_le_integral_Ioi_mul_of_monotoneOn hg₀ hg₁ hg hm hf.neg
      (by simpa using hfg.neg)

end Steffensen
