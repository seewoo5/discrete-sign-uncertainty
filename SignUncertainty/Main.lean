import SignUncertainty.NegativeSign.MinusValue
import SignUncertainty.PositiveSign.Regularity
import SignUncertainty.Discrete.Tent
import SignUncertainty.UpperBound.Upper
/-!
# The limiting assertion of Conjecture 3.4

`lim_{q → ∞} A_s^disc(q)/√(2q+1) = A_s(1)` for `s = ±1`
(Gonçalves–Oliveira e Silva–Ramos, *New sign uncertainty principles*, Conjecture 3.4), which is
Theorem 1.1 of the manuscript `discrete-sign-uncertainty.tex` (`tendsto_discConst_div_sqrt`). As
in §3 of the manuscript, it combines

* Proposition 3.1, `limsup ≤ A_s(1)` (`eventually_discConst_div_lt`), which discretizes the
  functions of Proposition 2.2 (`preparedApprox`, `eventually_feasible_of_prepared`);
* Proposition 3.4, `A_s(1) ≤ liminf` (`signConst_le_of_frequently`).

The earlier form `tendsto_discConst_div_sqrt_of_preparedApprox`, conditional on Proposition 2.2,
is kept.

Prepared functions exist for `s = +1` by the strict-origin approximation of the regularity
paper (`strictOriginApproximation`, formalized in `Regularity.lean`, and `preparedApprox_plus`),
and for `s = -1` (`preparedApprox_minus`) from the extremal function of `A₋(1)` and the value
`A₋(1) = 1` (`signConst_neg_one`). That value is proved without the discrete tent bound
(`feasible_tent`, `discConst_neg_le_ceil`), which is not used in this file. The main theorem has
no hypotheses.
-/

open MeasureTheory Real Finset Filter Topology
open Informal

namespace SignUncertainty

/-- If every `R > A_s(1)` gives eventual feasibility of `(⌈R √(2q+1)⌉, q)`, then
`A_s^disc(q)/√(2q+1) → A_s(1)`. -/
theorem tendsto_discConst_of_eventually_feasible {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hup : ∀ R, signConst s < R → ∀ᶠ q : ℕ in atTop, FeasibleVec s q ⌈R * √(2 * q + 1)⌉₊) :
    Tendsto (fun q : ℕ => (discConst s q : ℝ) / √(2 * q + 1)) atTop (𝓝 (signConst s)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_contra! hcon
    exact ha.not_ge <| signConst_le_of_frequently hs <| (((hup _ (lt_add_one _)).mono fun q hq =>
      feasibleVec_discConst hq).and_frequently hcon).mono fun q h =>
      ⟨_, h.1, (div_le_iff₀ (by positivity)).1 h.2⟩
  · obtain ⟨R, hRA, hRb⟩ := exists_between hb
    filter_upwards [hup R hRA, (tendsto_nat_ceil_mul_div_atTop ((signConst_nonneg s).trans hRA.le)
      |>.comp <| tendsto_sqrt_atTop.comp <| tendsto_atTop_add_const_right _ _ <|
        tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).eventually_lt_const hRb] with q hq hq'
    exact (div_le_div_of_nonneg_right (Nat.cast_le.2 (discConst_le hq))
      (sqrt_nonneg _)).trans_lt hq'

set_option doc.verso true in
/-- *Conjecture 3.4, limiting assertion, for either sign*, given prepared functions at every
radius above $`A_s(1)`: the reverse inequality and the transfer of prepared functions. -/
theorem tendsto_discConst_div_sqrt_of_preparedApprox {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : PreparedApprox s) :
    Tendsto (fun q : ℕ => (discConst s q : ℝ) / √(2 * q + 1)) atTop (𝓝 (signConst s)) :=
  tendsto_discConst_of_eventually_feasible hs fun R hR =>
    (h R hR).elim fun _ => eventually_feasible_of_prepared hs ((signConst_nonneg s).trans_lt hR)

set_option doc.verso true in
/-- *Conjecture 3.4, limiting assertion, $`s = +1`*. -/
theorem tendsto_discConst_one_div_sqrt :
    Tendsto (fun q : ℕ => (discConst 1 q : ℝ) / √(2 * q + 1)) atTop (𝓝 (signConst 1)) :=
  tendsto_discConst_div_sqrt_of_preparedApprox (.inl rfl)
    (preparedApprox_plus strictOriginApproximation)

set_option doc.verso true in
/-- *Conjecture 3.4, limiting assertion, $`s = -1`*, without hypotheses. -/
theorem tendsto_discConst_neg_one_div_sqrt :
    Tendsto (fun q : ℕ => (discConst (-1) q : ℝ) / √(2 * q + 1)) atTop (𝓝 (signConst (-1))) :=
  tendsto_discConst_div_sqrt_of_preparedApprox (.inr rfl) preparedApprox_minus

/-- For `s = -1` the limit is `A₋(1) = 1`. -/
theorem tendsto_discConst_neg_one :
    Tendsto (fun q : ℕ => (discConst (-1) q : ℝ) / √(2 * q + 1)) atTop (𝓝 1) := by
  simpa [signConst_neg_one] using tendsto_discConst_neg_one_div_sqrt

set_option doc.verso true in
/-- *Proposition 2.2.* For $`s \in \{+1, -1\}` and $`R > \mathrm A_s(1)` there is a continuous
real even $`h` with $`|h(x)| = O((1+x^2)^{-1})` such that $`\hat h = sh`, $`sh(0) < 0` and
$`h(x) > 0` for all $`|x| \ge R`. -/
@[blueprint "prop:strict-sup" (autoDeps := true)]
theorem preparedApprox {s : ℝ} (hs : s = 1 ∨ s = -1) : PreparedApprox s :=
  hs.elim (· ▸ preparedApprox_plus strictOriginApproximation) (· ▸ preparedApprox_minus)

/-- For every `R > A_s(1)` the pair `(⌈R √(2q+1)⌉, q)` is eventually feasible: the construction
in the proof of Proposition 3.1, applied to the function of Proposition 2.2. -/
theorem eventually_feasible_ceil {s : ℝ} (hs : s = 1 ∨ s = -1) {R : ℝ} (hR : signConst s < R) :
    ∀ᶠ q : ℕ in atTop, FeasibleVec s q ⌈R * √(2 * q + 1)⌉₊ :=
  (preparedApprox hs R hR).elim fun _ =>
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
/-- *Theorem 1.1*, the limiting assertion of Conjecture 3.4 of Gonçalves–Oliveira e Silva–Ramos.
For each $`s \in \{+1, -1\}`,
$$`\lim_{q\to\infty}\frac{\mathrm A_s^{\mathrm{disc}}(q)}{\sqrt{2q+1}} = \mathrm A_s(1).` -/
@[blueprint "thm:limit" (autoDeps := true)]
theorem tendsto_discConst_div_sqrt {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun q : ℕ => (discConst s q : ℝ) / √(2 * q + 1)) atTop (𝓝 (signConst s)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => eventually_discConst_div_lt hs hb⟩
  by_contra! hcon
  exact ha.not_ge <| signConst_le_of_frequently hs <|
    (((eventually_feasible_ceil hs (lt_add_one _)).mono fun q hq =>
      feasibleVec_discConst hq).and_frequently hcon).mono fun q h =>
      ⟨_, h.1, (div_le_iff₀ (by positivity)).1 h.2⟩

end SignUncertainty
