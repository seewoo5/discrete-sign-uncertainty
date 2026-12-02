import SignUncertainty.NegativeSign.MinusValue
import SignUncertainty.PositiveSign.Regularity
import SignUncertainty.Discrete.Tent
import SignUncertainty.UpperBound.Upper
/-!
# Theorem 1.1 of the manuscript

Theorem 1.1 of the manuscript `discrete-sign-uncertainty.tex` (`tendsto_discConst_div_sqrt`):
`lim_{q → ∞} A_s^disc(q)/√(2q+1) = A_s(1)` for `s = ±1`. This is the limiting assertion of
Conjecture 3.4 of Gonçalves–Oliveira e Silva–Ramos 2023. As in §3 of the manuscript, the proof
combines

* Proposition 3.1, `limsup ≤ A_s(1)` (`eventually_discConst_div_lt`), which discretizes the
  functions of Proposition 2.2 (`preparedApprox`, `eventually_feasible_of_prepared`);
* Proposition 3.4, `A_s(1) ≤ liminf` (`signConst_le_of_frequently`).

Proposition 2.2 for `s = +1` (`preparedApprox_plus`) rests on (2.14) of
Gonçalves–Oliveira e Silva–Ramos 2021, in the form `StrictOriginApproximation`, which is proved
as `strictOriginApproximation` (`PositiveSign/Regularity.lean`). For `s = -1`
(`preparedApprox_minus`) it rests on the extremal function of `A₋(1)` and the value `A₋(1) = 1`
(`signConst_neg_one`). That value is proved without the discrete tent bound (`feasible_tent`,
`discConst_neg_le_ceil`), which is not used in this file. The main theorem has no hypotheses.

The form `tendsto_discConst_div_sqrt_of_preparedApprox` of Theorem 1.1, conditional on
Proposition 2.2, is kept. For `s = -1` it gives the value `1` of the limit
(`tendsto_discConst_neg_one`) without the input from Gonçalves–Oliveira e Silva–Ramos 2021.

* Gonçalves–Oliveira e Silva–Ramos 2023: F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos,
  *New sign uncertainty principles*, Discrete Analysis 2023, arXiv:2003.10771v4.
* Gonçalves–Oliveira e Silva–Ramos 2021: F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos,
  *On regularity and mass concentration phenomena for the sign uncertainty principle*,
  J. Geom. Anal. 31 (2021), arXiv:2003.10765v2.
-/

open MeasureTheory Real Finset Filter Topology
open Informal

namespace SignUncertainty

/-- If for every `R > A_s(1)` the pair `(⌈R √(2q+1)⌉, q)` is eventually feasible, then
`A_s^disc(q)/√(2q+1) → A_s(1)`: the end of the proof of Proposition 3.1 of the manuscript,
together with Proposition 3.4. -/
theorem tendsto_discConst_of_eventually_feasible {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hup : ∀ R, signConst s < R → ∀ᶠ q : ℕ in atTop, FeasibleVec s q ⌈R * √(2 * q + 1)⌉₊) :
    Tendsto (fun q : ℕ ↦ (discConst s q : ℝ) / √(2 * q + 1)) atTop (𝓝 (signConst s)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_contra! hcon
    exact ha.not_ge <| signConst_le_of_frequently hs <| (((hup _ (lt_add_one _)).mono fun _ ↦
      feasibleVec_discConst).and_frequently hcon).mono fun q h ↦
      ⟨_, h.1, (div_le_iff₀ (by positivity)).1 h.2⟩
  · obtain ⟨R, hRA, hRb⟩ := exists_between hb
    filter_upwards [hup R hRA, (tendsto_nat_ceil_mul_div_atTop ((signConst_nonneg s).trans hRA.le)
      |>.comp <| tendsto_sqrt_atTop.comp <| tendsto_atTop_add_const_right _ _ <|
        tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).eventually_lt_const hRb] with q hq hq'
    exact (div_le_div_of_nonneg_right (Nat.cast_le.2 (discConst_le hq))
      (sqrt_nonneg _)).trans_lt hq'

set_option doc.verso true in
/-- Theorem 1.1 of the manuscript for one sign $`s`, assuming the conclusion of Proposition 2.2
of the manuscript for $`s` ({lit}`PreparedApprox s`). -/
theorem tendsto_discConst_div_sqrt_of_preparedApprox {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : PreparedApprox s) :
    Tendsto (fun q : ℕ ↦ (discConst s q : ℝ) / √(2 * q + 1)) atTop (𝓝 (signConst s)) :=
  tendsto_discConst_of_eventually_feasible hs fun R hR ↦
    (h R hR).elim fun _ ↦ eventually_feasible_of_prepared hs ((signConst_nonneg s).trans_lt hR)

/-- The case `s = -1` of Theorem 1.1 of the manuscript, with the value `A₋(1) = 1`:
`A₋^disc(q)/√(2q+1) → 1`. It uses Proposition 2.2 of the manuscript only for `s = -1`
(`preparedApprox_minus`), and hence not the input from Gonçalves–Oliveira e Silva–Ramos 2021. -/
theorem tendsto_discConst_neg_one :
    Tendsto (fun q : ℕ ↦ (discConst (-1) q : ℝ) / √(2 * q + 1)) atTop (𝓝 1) := by
  simpa [signConst_neg_one] using
    tendsto_discConst_div_sqrt_of_preparedApprox (.inr rfl) preparedApprox_minus

set_option doc.verso true in
/-- *Proposition 2.2.* For $`s \in \{+1, -1\}` and $`R > \mathrm A_s(1)` there is a continuous
real even $`h` with $`|h(x)| = O((1+x^2)^{-1})` such that $`\hat h = sh`, $`sh(0) < 0` and
$`h(x) > 0` for all $`|x| \ge R`. -/
@[blueprint "prop:strict-sup" (autoDeps := true)]
theorem preparedApprox {s : ℝ} (hs : s = 1 ∨ s = -1) : PreparedApprox s :=
  hs.elim (· ▸ preparedApprox_plus strictOriginApproximation) (· ▸ preparedApprox_minus)

/-- For every `R > A_s(1)` the pair `(⌈R √(2q+1)⌉, q)` is eventually feasible: the construction
in the proof of Proposition 3.1 of the manuscript, applied to the function of Proposition 2.2. -/
theorem eventually_feasible_ceil {s : ℝ} (hs : s = 1 ∨ s = -1) {R : ℝ} (hR : signConst s < R) :
    ∀ᶠ q : ℕ in atTop, FeasibleVec s q ⌈R * √(2 * q + 1)⌉₊ :=
  (preparedApprox hs R hR).elim fun _ ↦
    eventually_feasible_of_prepared hs ((signConst_nonneg s).trans_lt hR)

set_option doc.verso true in
/-- *Proposition 3.1*,
$`\limsup_q \mathrm A_s^{\mathrm{disc}}(q)/\sqrt{2q+1} \le \mathrm A_s(1)`, in the form: every
$`b > \mathrm A_s(1)` exceeds $`\mathrm A_s^{\mathrm{disc}}(q)/\sqrt{2q+1}` for all large $`q`. -/
@[blueprint "prop:lim-upperbound" (autoDeps := true)]
theorem eventually_discConst_div_lt {s : ℝ} (hs : s = 1 ∨ s = -1) {b : ℝ}
    (hb : signConst s < b) : ∀ᶠ q : ℕ in atTop, (discConst s q : ℝ) / √(2 * q + 1) < b := by
  obtain ⟨R, hRA, hRb⟩ := exists_between hb
  filter_upwards [eventually_feasible_ceil hs hRA, (tendsto_nat_ceil_mul_div_atTop
    ((signConst_nonneg s).trans hRA.le) |>.comp <| tendsto_sqrt_atTop.comp <|
      tendsto_atTop_add_const_right _ _ <|
        tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).eventually_lt_const hRb] with q hq hq'
  exact (div_le_div_of_nonneg_right (Nat.cast_le.2 (discConst_le hq)) (sqrt_nonneg _)).trans_lt hq'

set_option doc.verso true in
/-- *Theorem 1.1*, the limiting assertion of Conjecture 3.4 of Gonçalves–Oliveira e Silva–Ramos
2023. For each $`s \in \{+1, -1\}`,
$$`\lim_{q\to\infty}\frac{\mathrm A_s^{\mathrm{disc}}(q)}{\sqrt{2q+1}} = \mathrm A_s(1).` -/
@[blueprint "thm:limit" (autoDeps := true)]
theorem tendsto_discConst_div_sqrt {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun q : ℕ ↦ (discConst s q : ℝ) / √(2 * q + 1)) atTop (𝓝 (signConst s)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ eventually_discConst_div_lt hs hb⟩
  by_contra! hcon
  exact ha.not_ge <| signConst_le_of_frequently hs <|
    (((eventually_feasible_ceil hs (lt_add_one _)).mono fun _ ↦
      feasibleVec_discConst).and_frequently hcon).mono fun q h ↦
      ⟨_, h.1, (div_le_iff₀ (by positivity)).1 h.2⟩

end SignUncertainty
