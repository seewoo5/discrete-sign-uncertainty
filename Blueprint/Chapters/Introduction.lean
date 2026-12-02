import Verso
import VersoManual
import VersoBlueprint
import SignUncertainty.Main
import SignUncertainty.Discrete.UniformMinus.Main
open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Introduction" =>

This blueprint follows the manuscript _Discrete sign uncertainty constants_ section by
section: this chapter is its §1, and the next three are §§2–4. Every node is labeled by the
manuscript's LaTeX label of the statement it formalizes. A label with a suffix after a dot, such
as `prop:strict-sup.plus`, is a step in the proof of that statement which the formalization
states separately. A label starting with `cite:` is a result that the manuscript cites and the
formalization proves; these are collected in a separate chapter. Statement and equation numbers
without a paper name, such as "Proposition 3.2", refer to the draft of the manuscript as of
2026-12-01; a number from another paper always names that paper. The blueprint numbers its nodes
differently.

# Definitions

The continuous problem uses the Fourier transform
$`\hat f(\xi) = \int_{\mathbb R} f(x)e^{-2\pi ix\xi}\,dx` of (1.1), in dimension $`d = 1`.

{blueprint_node "eqn:rf"}

{blueprint_node "eqn:def-Ad.class"}

{blueprint_node "eqn:def-Ad"}

The discrete problem lives on $`\mathbb Z/N\mathbb Z`, $`N = 2q + 1`, with the representatives
$`-q, \ldots, q`.

{blueprint_node "eqn:dft"}

{blueprint_node "eqn:defAdiscsp"}

{blueprint_node "eqn:def-disc-last-sign-change"}

{blueprint_node "eqn:def-disc-sup-const"}

The definitions above use functions on $`\mathbb Z/N\mathbb Z` and Mathlib's discrete Fourier
transform. The proofs instead use vectors $`v : \mathbb Z \to \mathbb R`, read at the
representatives $`-q, \ldots, q`, and the cosine form of the transform. The two descriptions give
the same feasibility, hence the same constant.

{blueprint_node "eqn:dft.cosine"}

{blueprint_node "eqn:def-disc-last-sign-change.vectors"}

{blueprint_node "eqn:def-disc-last-sign-change.equiv"}

# Main results

The proofs of these theorems are at the end of the chapters on §3 and §4.

{blueprint_node "thm:limit"}

{blueprint_node "thm:negdiscexact"}

{blueprint_node "thm:summation-neg-one-general"}
