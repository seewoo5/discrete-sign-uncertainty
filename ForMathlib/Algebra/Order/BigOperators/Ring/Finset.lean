module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Nonnegativity of a product paired by an involution

If an involution `σ` of a finset `s` pairs each factor `f a` with `f (σ a)` so that every pair
has a nonnegative product, and every fixed point has a nonnegative factor, then `∏ a ∈ s, f a`
is nonnegative. No factor needs to be nonnegative on its own.

Upstream target: `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`, section
`OrderedCommSemiring`.

## Main results

* `Finset.prod_nonneg_of_involution`: the product is nonnegative when the paired products and
  the fixed factors are.
-/

public section

namespace Finset

variable {ι R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- A product is nonnegative if an involution `σ` of `s` makes every paired product
`f a * f (σ a)` nonnegative and every factor at a fixed point of `σ` nonnegative. -/
theorem prod_nonneg_of_involution {s : Finset ι} {f : ι → R} (σ : ι → ι)
    (hσ : ∀ a ∈ s, σ a ∈ s) (hσσ : ∀ a ∈ s, σ (σ a) = a)
    (hpair : ∀ a ∈ s, 0 ≤ f a * f (σ a)) (hfix : ∀ a ∈ s, σ a = a → 0 ≤ f a) :
    0 ≤ ∏ a ∈ s, f a := by
  classical
  induction s using Finset.strongInduction with | H s ih => ?_
  obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
  · simp
  have hsub : {a, σ a} ⊆ s := by simp [insert_subset_iff, ha, hσ]
  rw [← prod_sdiff hsub]
  refine mul_nonneg (ih _ (sdiff_ssubset hsub (by simp)) (by grind) (by grind) (by grind)
    (by grind)) ?_
  by_cases h : σ a = a
  · simpa [h] using hfix a ha h
  · simpa [prod_pair (Ne.symm h)] using hpair a ha

end Finset
