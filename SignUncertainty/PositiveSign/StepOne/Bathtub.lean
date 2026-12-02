import ForMathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import SignUncertainty.Defs
/-!
# Bathtub inequalities

For `0 ≤ h ≤ 1` with mass `m` and an increasing weight `w`, the weighted mass `∫ h w` is at most
`∫ w` over the rightmost interval of length `m`, and at least `∫ w` over the leftmost one. This is
Lemma 11 of Gonçalves–Oliveira e Silva–Steinerberger 2017 for a nondecreasing weight, together with
its lower bound on a half-line. Step 1 of §2.1 of Gonçalves–Oliveira e Silva–Ramos 2021 uses these
inequalities for (2.3)–(2.5), (2.9) and (5.4), citing Lemmas 11 and 12 of
Gonçalves–Oliveira e Silva–Steinerberger 2017. The proofs apply Steffensen's inequality from
`ForMathlib`.

## References

* F. Gonçalves, D. Oliveira e Silva, S. Steinerberger, *Hermite polynomials, linear flows on the
  torus, and an uncertainty principle for roots*, J. Math. Anal. Appl. 451 (2017).
* F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos, *On regularity and mass concentration
  phenomena for the sign uncertainty principle*, J. Geom. Anal. 31 (2021), arXiv:2003.10765v2.
-/

open MeasureTheory Set
open Informal

namespace SignUncertainty

set_option doc.verso true in
/-- *Lemma 11 of Gonçalves–Oliveira e Silva–Steinerberger 2017, upper bound*: on $`[a, b]`, mass
$`m` of $`0 \le h \le 1` against an increasing $`w` is at most $`\int_{b-m}^{b} w`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.bathtub-upper" (autoDeps := true)]
theorem bathtub_upper {a b m : ℝ} (hab : a ≤ b) {h w : ℝ → ℝ} (hh0 : ∀ x ∈ Icc a b, 0 ≤ h x)
    (hh1 : ∀ x ∈ Icc a b, h x ≤ 1) (hhi : IntervalIntegrable h volume a b)
    (hm : ∫ x in a..b, h x = m) (hw : MonotoneOn w (Icc a b)) :
    ∫ x in a..b, h x * w x ≤ ∫ x in (b - m)..b, w x := by
  simpa only [mul_comm] using
    intervalIntegral_mul_le_intervalIntegral_of_monotoneOn hab hh0 hh1 hhi hm hw

set_option doc.verso true in
/-- *Lemma 11 of Gonçalves–Oliveira e Silva–Steinerberger 2017, lower bound*: on $`[a, b]`, mass
$`m` of $`0 \le h \le 1` against an increasing $`w` is at least $`\int_a^{a+m} w`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.bathtub-lower" (autoDeps := true)]
theorem bathtub_lower {a b m : ℝ} (hab : a ≤ b) {h w : ℝ → ℝ} (hh0 : ∀ x ∈ Icc a b, 0 ≤ h x)
    (hh1 : ∀ x ∈ Icc a b, h x ≤ 1) (hhi : IntervalIntegrable h volume a b)
    (hm : ∫ x in a..b, h x = m) (hw : MonotoneOn w (Icc a b)) :
    ∫ x in a..(a + m), w x ≤ ∫ x in a..b, h x * w x := by
  simpa only [mul_comm] using
    intervalIntegral_le_intervalIntegral_mul_of_monotoneOn hab hh0 hh1 hhi hm hw

set_option doc.verso true in
/-- *Lemma 11 of Gonçalves–Oliveira e Silva–Steinerberger 2017, lower bound on a half-line*: on
$`(a, \infty)`, mass $`m` of $`0 \le h \le 1` against an increasing $`w` with $`h w` integrable
is at least $`\int_a^{a+m} w`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.bathtub-lower-ioi" (autoDeps := true)]
theorem bathtub_lower_Ioi {a m : ℝ} {h w : ℝ → ℝ} (hh0 : ∀ x ∈ Ioi a, 0 ≤ h x)
    (hh1 : ∀ x ∈ Ioi a, h x ≤ 1) (hhi : IntegrableOn h (Ioi a)) (hm : ∫ x in Ioi a, h x = m)
    (hw : MonotoneOn w (Ici a)) (hhw : IntegrableOn (fun x ↦ h x * w x) (Ioi a)) :
    ∫ x in a..(a + m), w x ≤ ∫ x in Ioi a, h x * w x := by
  simpa only [mul_comm] using intervalIntegral_le_integral_Ioi_mul_of_monotoneOn hh0 hh1 hhi hm hw
    (by simpa only [mul_comm] using hhw)

end SignUncertainty
