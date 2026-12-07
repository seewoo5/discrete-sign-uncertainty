import Verso
import VersoManual
import VersoBlueprint
import SignUncertainty.Main
import SignUncertainty.Discrete.UniformMinus.Main
open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Introduction" =>

This blueprint follows the manuscript _Discrete sign uncertainty constants and their limits_: this
chapter is its §1, the next three are §§2–4, and the last two hold the cited results it proves
and Appendix A. Nodes carry the manuscript's labels; `prop:strict-sup.plus` is a step of a
proof, and `cite:` marks a cited result. Bare numbers refer to the draft of 2026-12-06.

:::group "grp:main"
1 Main results
:::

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

The proofs write a function by its values $`v` at $`-q, \ldots, q` and use the real cosine
form of the transform, which agrees with (1.4) for even functions.

{blueprint_node "eqn:dft.cosine"}

# Main results

Their proofs end the chapters on §3 and §4.

{blueprint_node "thm:limit"}

{blueprint_node "thm:negdiscexact"}

{blueprint_node "thm:summation-neg-one-general"}
