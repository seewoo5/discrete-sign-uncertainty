import OptimalFunctions.SignUncertainty.PositiveSign.Hermite
import OptimalFunctions.SignUncertainty.PositiveSign.Minimizer
import OptimalFunctions.SignUncertainty.PositiveSign.StepOne.Origin
import OptimalFunctions.SignUncertainty.PositiveSign.StrictOrigin
/-!
# The strict-origin Schwartz approximation

The equality `A₊(1) = Ã₊^𝒮(1)` of (2.14) in the regularity paper, in the form
`StrictOriginApproximation`, following the paper's argument:

* a minimizer `F` exists (`exists_minimizer`);
* if `F(0) = 0`, Step 1 (`exists_neg_near_origin`), with the bound `A₊(1) ≤ 0.595`
  (`signConst_one_le`), makes `F` negative arbitrarily close to `0⁺`; if `F(0) < 0` this is
  continuity;
* Proposition 3 and Lemma 4 (`strict_origin_schwartz`) then give Schwartz strict-origin
  self-dual functions with radius arbitrarily close to `A₊(1)`.
-/

open MeasureTheory Real Filter Topology
open Informal
open scoped FourierTransform SchwartzMap

namespace Research.SignUncertainty

set_option doc.verso true in
/-- The input of the case $`s = +1` of Proposition 2.2, from Gonçalves–Oliveira e Silva–Ramos 2021
(§2.2, Lemma 4 and (2.14)): for every $`R > \mathrm A_+(1)` there is a Schwartz function
$`h \in \mathscr A_+(1)` with $`\hat h = h`, $`h(0) < 0` and $`r(h) < R`. -/
@[blueprint "cite:GoncalvesOliveiraRamos2021.strict-origin" (autoDeps := true)]
theorem strictOriginApproximation : StrictOriginApproximation := fun R hR => by
  obtain ⟨F, hF, hFF, htail, hnorm⟩ := exists_minimizer exists_admissible_one
  refine strict_origin_schwartz hF hFF htail (fun ε hε => ?_) hR
  obtain h0 | h0 := (one_mul (F 0) ▸ hF.origin).eq_or_lt
  · exact exists_neg_near_origin hF hFF h0 hnorm signConst_one_le htail hε
  · exact (Eventually.and (Ioo_mem_nhdsGT hε) <| nhdsWithin_le_nhds <|
      (hF.continuous.tendsto 0).eventually_lt_const h0).exists.imp fun _ => and_assoc.1

end Research.SignUncertainty
