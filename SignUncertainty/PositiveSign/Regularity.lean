import SignUncertainty.PositiveSign.Hermite
import SignUncertainty.PositiveSign.Minimizer
import SignUncertainty.PositiveSign.StepOne.Origin
import SignUncertainty.PositiveSign.StrictOrigin
/-!
# The strict-origin Schwartz approximation

This file proves a result of Gonçalves–Oliveira e Silva–Ramos 2021, not of the manuscript: the
equality `A₊(1) = Ã₊^𝒮(1)` given by the chain (2.14) in §2.2 of Gonçalves–Oliveira e Silva–Ramos
2021, in the form `StrictOriginApproximation`: for every `R > A₊(1)` there is a real even
self-dual Schwartz function `h ∈ 𝒜₊(1)` with `h(0) < 0` and `r(h) < R`. The manuscript cites it
(as §2.2, Lemma 4 and (2.14) of Gonçalves–Oliveira e Silva–Ramos 2021) in the proof of its
Proposition 2.4 for `s = +1`. The proof follows §2 of Gonçalves–Oliveira e Silva–Ramos 2021:

* a minimizer `F` exists (`exists_minimizer`, a result of §3 of Gonçalves–Oliveira e
  Silva–Steinerberger 2017), since `𝒜₊(1)` is nonempty (`exists_admissible_one`);
* if `F(0) = 0`, Step 1 of §2.1 of Gonçalves–Oliveira e Silva–Ramos 2021
  (`exists_neg_near_origin`), with the bound `A₊(1) ≤ 0.595` of Theorem 2 of
  Gonçalves–Oliveira e Silva–Steinerberger 2017 (`signConst_one_le`), makes `F` negative
  arbitrarily close to `0⁺`; if `F(0) < 0` this is continuity;
* Proposition 3 and Lemma 4 of §2.2 of Gonçalves–Oliveira e Silva–Ramos 2021
  (`strict_origin_schwartz`) then give Schwartz strict-origin self-dual functions with radius
  arbitrarily close to `A₊(1)`.

## References

* Gonçalves–Oliveira e Silva–Ramos 2021: F. Gonçalves, D. Oliveira e Silva, J. P. G. Ramos,
  *On regularity and mass concentration phenomena for the sign uncertainty principle*,
  J. Geom. Anal. 31 (2021), arXiv:2003.10765v2.
* Gonçalves–Oliveira e Silva–Steinerberger 2017: F. Gonçalves, D. Oliveira e Silva,
  S. Steinerberger, *Hermite polynomials, linear flows on the torus, and an uncertainty principle
  for roots*, J. Math. Anal. Appl. 451 (2017).
-/

open MeasureTheory Real Filter Topology
open Informal
open scoped FourierTransform SchwartzMap

namespace SignUncertainty

set_option doc.verso true in
/-- *The strict-origin approximation of Gonçalves–Oliveira e Silva–Ramos 2021* (§2.2, Lemma 4 and
(2.14)), not a result of the manuscript; the manuscript uses it in the case $`s = +1` of its
Proposition 2.4. For every $`R > \mathrm A_+(1)` there is a Schwartz function
$`h \in \mathscr A_+(1)` with $`\hat h = h`, $`h(0) < 0` and $`r(h) < R`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.strict-origin" (autoDeps := true)]
theorem strictOriginApproximation : StrictOriginApproximation := fun R hR ↦ by
  obtain ⟨F, hF, hFF, htail, hnorm⟩ := exists_minimizer exists_admissible_one
  refine strict_origin_schwartz hF hFF htail (fun ε hε ↦ ?_) hR
  obtain h0 | h0 := (one_mul (F 0) ▸ hF.origin).eq_or_lt
  · exact exists_neg_near_origin hF hFF h0 hnorm signConst_one_le htail hε
  · exact (Eventually.and (Ioo_mem_nhdsGT hε) <| nhdsWithin_le_nhds <|
      (hF.continuous.tendsto 0).eventually_lt_const h0).exists.imp fun _ ↦ and_assoc.1

end SignUncertainty
