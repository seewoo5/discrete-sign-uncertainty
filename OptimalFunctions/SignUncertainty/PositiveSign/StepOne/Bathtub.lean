import ForMathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import OptimalFunctions.SignUncertainty.Defs
/-!
# Bathtub inequalities

For `0 ≤ h ≤ 1` with mass `m` and an increasing weight `w`, the weighted mass `∫ h w` is at most
`∫ w` over the rightmost interval of length `m`, and at least `∫ w` over the leftmost one. These
are the rearrangement inequalities (Gonçalves–Oliveira e Silva–Steinerberger, Lemmas 11–12) used
in §2.1 of the regularity paper.
-/

open MeasureTheory Set
open Informal

namespace Research.SignUncertainty

set_option doc.verso true in
/-- *Bathtub, upper*: on $`[a, b]`, mass $`m` of $`0 \le h \le 1` against an increasing $`w` is at
most $`\int_{b-m}^{b} w`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.bathtub-upper" (autoDeps := true)]
theorem bathtub_upper {a b m : ℝ} (hab : a ≤ b) {h w : ℝ → ℝ} (hh0 : ∀ x ∈ Icc a b, 0 ≤ h x)
    (hh1 : ∀ x ∈ Icc a b, h x ≤ 1) (hhi : IntervalIntegrable h volume a b)
    (hm : ∫ x in a..b, h x = m) (hw : MonotoneOn w (Icc a b)) :
    ∫ x in a..b, h x * w x ≤ ∫ x in (b - m)..b, w x := by
  simpa only [mul_comm] using
    intervalIntegral_mul_le_intervalIntegral_of_monotoneOn hab hh0 hh1 hhi hm hw

set_option doc.verso true in
/-- *Bathtub, lower*: on $`[a, b]`, mass $`m` of $`0 \le h \le 1` against an increasing $`w` is at
least $`\int_a^{a+m} w`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.bathtub-lower" (autoDeps := true)]
theorem bathtub_lower {a b m : ℝ} (hab : a ≤ b) {h w : ℝ → ℝ} (hh0 : ∀ x ∈ Icc a b, 0 ≤ h x)
    (hh1 : ∀ x ∈ Icc a b, h x ≤ 1) (hhi : IntervalIntegrable h volume a b)
    (hm : ∫ x in a..b, h x = m) (hw : MonotoneOn w (Icc a b)) :
    ∫ x in a..(a + m), w x ≤ ∫ x in a..b, h x * w x := by
  simpa only [mul_comm] using
    intervalIntegral_le_intervalIntegral_mul_of_monotoneOn hab hh0 hh1 hhi hm hw

set_option doc.verso true in
/-- *Bathtub, lower, on a half-line*: on $`(a, \infty)`, mass $`m` of $`0 \le h \le 1` against an
increasing $`w` is at least $`\int_a^{a+m} w`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.bathtub-lower-ioi" (autoDeps := true)]
theorem bathtub_lower_Ioi {a m : ℝ} {h w : ℝ → ℝ} (hh0 : ∀ x ∈ Ioi a, 0 ≤ h x)
    (hh1 : ∀ x ∈ Ioi a, h x ≤ 1) (hhi : IntegrableOn h (Ioi a)) (hm : ∫ x in Ioi a, h x = m)
    (hw : MonotoneOn w (Ici a)) (hhw : IntegrableOn (fun x => h x * w x) (Ioi a)) :
    ∫ x in a..(a + m), w x ≤ ∫ x in Ioi a, h x * w x := by
  simpa only [mul_comm] using intervalIntegral_le_integral_Ioi_mul_of_monotoneOn hh0 hh1 hhi hm hw
    (by simpa only [mul_comm] using hhw)

end Research.SignUncertainty
