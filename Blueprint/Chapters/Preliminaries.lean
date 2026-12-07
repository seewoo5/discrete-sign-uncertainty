import Verso
import VersoManual
import VersoBlueprint
import SignUncertainty.Main
open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Preliminaries" =>

:::group "grp:preliminaries"
2 Preliminaries
:::

# Discrete Fourier analysis

:::proposition "prop:dft-basic" (lean := "SignUncertainty.dft_dft, SignUncertainty.sum_mul_dft") (autoDeps := true)
*Proposition 2.1.* Let $`f, g : \mathbb Z/N\mathbb Z \to \mathbb C`.
(1) $`\langle\hat f, \hat g\rangle = \langle f, g\rangle`; in particular $`\|\hat f\|_2 = \|f\|_2`.
(2) $`\hat{\hat f}(n) = f(-n)` for all $`n`; in particular $`\hat{\hat f} = f` if $`f` is even.
Lean works with real functions and the cosine form of the transform. It proves (2) for even
$`f`, and (1) in the form $`\sum_m \hat f(m)g(m) = \sum_m f(m)\hat g(m)`, which gives (1) for
real even functions by (2). The manuscript uses (1) only for real even functions.
:::

:::proof "prop:dft-basic" (parent := "grp:preliminaries")
Fourier inversion reduces to the orthogonality relation
$`\sum_{k=-q}^{q}\cos(2\pi jk/N) = N\,[N \mid j]`, which Lean proves from the Dirichlet-kernel
identity. For $`|n|, |m| \le q` the product-to-sum formula leaves
$`\tfrac N2([n = m] + [n = -m])`, and evenness gives $`f(m)`. The identity in (1) exchanges the
two sums.
:::

# Sign uncertainty principle

Proposition 2.2, the eigenfunction reduction for $`\mathscr A_s(d)` cited from Theorem 1.8 of
Gonçalves–Oliveira e Silva–Ramos 2023, has no node: the manuscript works in dimension one and
does not use it.

{blueprint_node "prop:eigen-reduction"}

:::proof "prop:eigen-reduction" (parent := "grp:preliminaries")
If $`f \in \mathscr A_s^{\mathrm{disc}}(q)` has $`k_s(f) \le k`, then $`g = (f + s\hat f)/2` is
real and even, $`\hat g = sg` by {uses "prop:dft-basic"}[], $`sg(0) \le 0`, $`g(q) \ge 1`, and
$`g(n) \ge 0` for $`k \le |n| \le q`. Conversely, for $`f` as in the second condition, $`f/f(q)`
lies in $`\mathscr A_s^{\mathrm{disc}}(q)`, since $`s\hat f = f` and $`\hat f(0) = sf(0) \le 0`.
:::

Proposition 2.4 is used in the proof of Proposition 3.1.

{blueprint_node "prop:strict-sup"}

:::proof "prop:strict-sup" (parent := "grp:preliminaries")
The case $`s = +1` is {uses "prop:strict-sup.plus"}[], and the case $`s = -1` is
{uses "prop:strict-sup.minus"}[].
:::

{blueprint_node "prop:strict-sup.class"}

{blueprint_node "prop:strict-sup.plus"}

:::proof "prop:strict-sup.plus" (parent := "grp:preliminaries")
Take $`h_0` from {uses "cite:GoncalvesOliveiraRamos2021.strict-origin"}[] and put
$`\varepsilon = -h_0(0)/2 > 0`. The Gaussian $`e^{-\pi x^2}` is its own Fourier transform, so
$`h = h_0 + \varepsilon e^{-\pi x^2}` satisfies $`\hat h = h` and $`h(0) = h_0(0)/2 < 0`. Since
$`r(h_0) < R`, $`h_0 \ge 0` on $`|x| \ge R`, where therefore $`h \ge \varepsilon e^{-\pi x^2} > 0`.
Schwartz functions are $`O((1+x^2)^{-1})`.
:::

For $`s = -1` the manuscript perturbs the function
$`g(x) = (\sin\pi x/\pi x)^2 - \max\{1 - |x|, 0\} = \hat G(x) - G(x)`, where
$`G(x) = \max\{1 - |x|, 0\}`.

{blueprint_node "prop:strict-sup.triangle-fourier"}

:::proof "prop:strict-sup.triangle-fourier" (parent := "grp:preliminaries")
By evenness the transform is $`2\int_0^1 (1 - x)\cos(2\pi x\xi)\,dx`. The antiderivative
$`(1 - x)\sin(2\pi x\xi)/(2\pi\xi) - \cos(2\pi x\xi)/(2\pi\xi)^2` gives
$`(1 - \cos 2\pi\xi)/(2\pi^2\xi^2) = (\sin\pi\xi/\pi\xi)^2`.
:::

{blueprint_node "prop:strict-sup.sinc-fourier"}

:::proof "prop:strict-sup.sinc-fourier" (parent := "grp:preliminaries")
Fourier inversion for the continuous integrable function $`G`, whose transform $`\hat G` is
integrable by {uses "prop:strict-sup.triangle-fourier"}[], together with evenness.
:::

{blueprint_node "prop:strict-sup.extremal"}

:::proof "prop:strict-sup.extremal" (parent := "grp:preliminaries")
The function $`g` is continuous, even and integrable, and
$`\hat g = G - \hat G = -g` by
{uses "prop:strict-sup.triangle-fourier"}[] and {uses "prop:strict-sup.sinc-fourier"}[]. The
function $`G` vanishes on $`|x| \ge 1`, so $`g \ge 0` there; also $`g(0) = 0`, and $`g(3/2) > 0`.
:::

{blueprint_node "prop:strict-sup.averaging"}

:::proof "prop:strict-sup.averaging" (parent := "grp:preliminaries")
As in the proof of Proposition 3 of Gonçalves–Oliveira e Silva–Ramos 2021, average translates.
Lean takes $`a = \min\{1/10, (R - 1)/2\}`, so that $`0 < a \le \min\{R - 1, 1/10\}` and
$`g(a) > 0`. The Fourier transform exchanges $`g(x - a) + g(x + a)` and
$`2\cos(2\pi ax)g(x)` up to sign, so $`\hat h_1 = -h_1`. Since $`g(0) = 0`,
$`h_1(0) = 2g(a) > 0`, and every summand of $`h_1` is nonnegative when $`|x| \ge 1 + a`, in
particular when $`|x| \ge R`. The Gaussian transform gives $`\hat h_2 = -h_2`; moreover
$`h_2(0) = -1`, and $`h_2 > 0` on $`|x| \ge 1` because $`e^{15\pi x^2/4} > 2` there. Hence
$`h = h_1 + g(a)h_2` has $`h(0) = g(a) > 0` and is positive on $`|x| \ge R`.
:::

{blueprint_node "prop:strict-sup.minus"}

:::proof "prop:strict-sup.minus" (parent := "grp:preliminaries")
By {uses "cite:GoncalvesOliveiraRamos2023.minus-lower"}[], $`R > \mathrm A_-(1) \ge 1`. Apply
{uses "prop:strict-sup.averaging"}[] to the function $`g` of {uses "prop:strict-sup.extremal"}[]:
$`g(0) = 0`, $`g \ge 0` on $`|x| \ge 1`, and $`g > 0` on $`(0, 1/10]`: for $`0 < x \le 1/10`,
$`\sin y/y > 1 - y^2/6 > 0` at $`y = \pi x \in (0, 1)` gives
$`g(x) > (1 - \pi^2x^2/6)^2 - (1 - x) > x(1 - \pi^2x/2) > 0`.
:::
