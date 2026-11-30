module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Support of iterated derivatives

The support of the `n`-th iterated derivative of a function `f : 𝕜 → F` is contained in the
topological support of `f`. In particular, the iterated derivatives of a function with compact
support have compact support.

These are the `iteratedDeriv` versions of `support_deriv_subset`, `tsupport_deriv_subset` and
`HasCompactSupport.deriv` (in `Mathlib/Analysis/Calculus/Deriv/Support.lean`) and of
`support_iteratedFDeriv_subset`, `tsupport_iteratedFDeriv_subset` and
`HasCompactSupport.iteratedFDeriv` (in `Mathlib/Analysis/Calculus/ContDiff/FTaylorSeries.lean`).

Upstream target: `Mathlib/Analysis/Calculus/IteratedDeriv/Defs.lean`, after
`norm_iteratedFDeriv_eq_norm_iteratedDeriv`.

## Main results

* `support_iteratedDeriv_subset`: `support (iteratedDeriv n f) ⊆ tsupport f`.
* `tsupport_iteratedDeriv_subset`: `tsupport (iteratedDeriv n f) ⊆ tsupport f`.
* `HasCompactSupport.iteratedDeriv`: if `f` has compact support, then so has
  `iteratedDeriv n f`.
-/

public section

open Function

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {f : 𝕜 → F}

/-- The support of the `n`-th iterated derivative of `f` is contained in the topological support
of `f`. -/
theorem support_iteratedDeriv_subset (n : ℕ) : support (iteratedDeriv n f) ⊆ tsupport f := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (support_comp_subset (map_zero _) _).trans (support_iteratedFDeriv_subset n)

/-- The topological support of the `n`-th iterated derivative of `f` is contained in the
topological support of `f`. -/
theorem tsupport_iteratedDeriv_subset (n : ℕ) : tsupport (iteratedDeriv n f) ⊆ tsupport f :=
  closure_minimal (support_iteratedDeriv_subset n) isClosed_closure

/-- The iterated derivatives of a function with compact support have compact support. -/
protected theorem HasCompactSupport.iteratedDeriv (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) :=
  hf.mono' (support_iteratedDeriv_subset n)
