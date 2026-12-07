import Verso
import VersoManual
import VersoBlueprint
import SignUncertainty.Discrete.SquareOrder
open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Appendix A: the construction for square orders" =>

Appendix A of the manuscript records the first construction found, for square orders: an
explicit self-Fourier function $`a` on $`\mathbb Z/\ell^2\mathbb Z` that proves Conjecture 3.7 of
Gonçalves, Oliveira e Silva and Ramos (arXiv:2003.10771v4, §3.1),
$$`\mathrm A_-^{\mathrm{disc}}\Bigl(\frac{\ell^2-1}{2}\Bigr) = \ell
\qquad \text{for odd } \ell \ge 3.`
This is also the case $`N = \ell^2` of {bpref "thm:negdiscexact"}[Theorem 1.2], whose proof does not
use this appendix. Write $`\ell = 2r + 1`, $`N = 2q + 1 = \ell^2`, $`A = \cos(\pi/\ell)` and
$`B = \cos(\pi/\ell^2)`, as in the manuscript.

:::group "grp:appendix"
6 Appendix A: the construction for square orders
:::

:::proposition "prop:square-certificate" (lean := "SignUncertainty.dft_sqWeight, SignUncertainty.sqWeight_nonneg, SignUncertainty.sqWeight_eq_zero, SignUncertainty.sqWeight_endpoint_pos") (autoDeps := true)
*Proposition A.1.* With $`v_r(n) = \mathbf 1_{n \equiv r \pmod\ell}`, the function
$$`a = 2(A + B)v_0 + B\bigl(v_1 + v_{-1} + 2\cos(2\pi n/\ell^2)v_0\bigr) + u + \hat u,`
$$`u(n) = v_r(n)\bigl(A - \cos(\pi(2n+1)/\ell^2)\bigr)
+ v_{-r}(n)\bigl(A - \cos(\pi(2n-1)/\ell^2)\bigr),`
satisfies $`\hat a = a`, $`a \ge 0`, $`a(n) = 0` for $`1 \le n \le \ell - 2`, and
$`a((\ell^2 - 1)/2) > 0`.
:::

:::proof "prop:square-certificate" (parent := "grp:appendix")
The four properties are {uses "prop:square-certificate.decomposition"}[] with
{uses "prop:dft-basic"}[], {uses "prop:square-certificate.nonneg"}[], and the computations below.
Write $`a = X + \hat X` with $`X` even. Then $`\hat{\hat X} = X`, so $`\hat a = \hat X + X = a`.
For $`1 \le n \le \ell - 2`, $`v_0(n) = v_{-1}(n) = 0`, while $`v_r(n) = 1` only at $`n = r`,
$`v_{-r}(n) = 1` only at $`n = r + 1`, and $`v_1(n) = 1` only at $`n = 1`; there the cosine
factors vanish, since $`\pi(2r + 1)/\ell^2 = \pi/\ell` and
$`2\pi r/\ell^2 - \pi/\ell = -\pi/\ell^2`.
The endpoint $`q = r + \ell r` lies in the coset of $`r`, and $`\pi(2q + 1)/\ell^2 = \pi`, so the
$`v_r` term contributes $`A + 1`; the other terms are nonnegative.
:::

# Coset indicators on the group of order ℓ²

{blueprint_node "prop:square-certificate.comb"}

{blueprint_node "prop:square-certificate.balanced-digits"}

:::proof "prop:square-certificate.balanced-digits" (parent := "grp:appendix")
Every $`n` with $`|n| \le q = r + \ell r` has a unique balanced base-$`\ell` expansion
$`n = i + \ell j` with $`|i|, |j| \le r`: $`i + r` is the remainder of $`n + r` modulo $`\ell`, and
$`j` is the quotient.
:::

{blueprint_node "prop:square-certificate.comb-fourier"}

:::proof "prop:square-certificate.comb-fourier" (parent := "grp:appendix")
By {uses "prop:square-certificate.balanced-digits"}[], a sum of $`v_a(n)G(n)` over the residues is
$`\sum_{|j| \le r} G(a + \ell j)` when $`|a| \le r`. For
$`G(n) = \cos(2\pi bn/\ell^2 + \varphi)\cos(2\pi nm/\ell^2)`, the product-to-sum formula gives two
sums $`\sum_{|j| \le r}\cos(2\pi cj/\ell + \gamma)`, equal to $`\ell\cos\gamma` when
$`\ell \mid c` and to $`0` otherwise. The conditions $`\ell \mid b + m` and $`\ell \mid b - m` are
$`v_{-b}(m) = 1` and $`v_b(m) = 1`.
:::

# The function a

{blueprint_node "prop:square-certificate.function"}

{blueprint_node "prop:square-certificate.decomposition"}

:::proof "prop:square-certificate.decomposition" (parent := "grp:appendix")
By {uses "prop:square-certificate.comb-fourier"}[], $`\hat v_a(m) = v_0(m)\cos(2\pi am/\ell^2)`,
and the modulated indicators in $`u` go to the cosets of $`\pm 1`, because
$`2\pi r/\ell^2 + \pi/\ell^2 = \pi/\ell`. Adding $`X` and $`\hat X` gives the formula for $`a`.
:::

{blueprint_node "prop:square-certificate.cos-odd-bound"}

:::proof "prop:square-certificate.cos-odd-bound" (parent := "grp:appendix")
Reduce $`t` modulo $`2M` to $`s \in [-M, M)`. Since $`s` is odd, $`1 \le |s| \le M`, so
$`\pi/M \le \pi|s|/M \le \pi` and $`\cos(\pi t/M) = \cos(\pi|s|/M) \le \cos(\pi/M)`.
:::

{blueprint_node "prop:square-certificate.nonneg"}

:::proof "prop:square-certificate.nonneg" (parent := "grp:appendix")
The coefficient on $`v_0` is nonnegative because $`A, B \ge 0`. On the coset $`n = r + \ell j` the
angle $`\pi(2n + 1)/\ell^2` is $`(2j + 1)\pi/\ell`, and on $`n = -r + \ell j` the angle
$`\pi(2n - 1)/\ell^2` is $`(2j - 1)\pi/\ell`. On $`n = \pm 1 + \ell j` the angles
$`2\pi rn/\ell^2 \mp \pi/\ell` are $`(2r\ell j \mp 1)\pi/\ell^2`, using $`2r = \ell - 1`. These are
odd multiples of $`\pi/\ell` or of $`\pi/\ell^2`, so
{uses "prop:square-certificate.cos-odd-bound"}[] bounds each cosine by $`A` or by $`B`.
:::

# The value at square order

{blueprint_node "prop:square-certificate.criterion"}

:::proof "prop:square-certificate.criterion" (parent := "grp:appendix")
By {uses "prop:eigen-reduction"}[], a function in $`\mathscr A_-^{\mathrm{disc}}(q)` with
$`k_-(\cdot) \le k` gives a real even $`f` with
$`\hat f = -f`, $`f(0) \ge 0`, $`f(q) > 0` and $`f(n) \ge 0` for $`k \le |n| \le q`. By
{uses "prop:dft-basic"}[] and $`\hat w = w`,
$`\sum_m w(m)f(m) = \sum_m w(m)\hat f(m) = -\sum_m w(m)f(m)`, so the sum is $`0`. But every term
is nonnegative, and the endpoint term $`w(q)f(q)` is positive.
:::

{blueprint_node "prop:square-certificate.lower-bound"}

:::proof "prop:square-certificate.lower-bound" (parent := "grp:appendix")
Apply {uses "prop:square-certificate.criterion"}[] with $`k = \ell - 1` to the function of
{uses "prop:square-certificate"}[].
:::

{blueprint_node "prop:square-certificate.value"}

:::proof "prop:square-certificate.value" (parent := "grp:appendix")
{uses "prop:neg-upper"}[] gives the upper bound $`\lceil\sqrt{2q + 1}\rceil = \ell`, and
{uses "prop:square-certificate.lower-bound"}[] gives $`k_-(f) \ge \ell` for every
$`f \in \mathscr A_-^{\mathrm{disc}}(q)`.
:::

{blueprint_node "prop:square-certificate.conjecture-3-7"}

:::proof "prop:square-certificate.conjecture-3-7" (parent := "grp:appendix")
For odd $`\ell = 2r + 1`, the integer $`q = (\ell^2 - 1)/2` satisfies $`2q + 1 = \ell^2`, so
{uses "prop:square-certificate.value"}[] applies.
:::
