import Verso
import VersoManual
import VersoBlueprint
import OptimalFunctions.SignUncertainty.Main
open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Preliminaries" =>

# Discrete Fourier analysis

:::proposition "prop:dft-basic" (lean := "Research.SignUncertainty.dft_dft, Research.SignUncertainty.sum_mul_dft") (autoDeps := true)
*Proposition 2.1*, items (2) and (3). If $`f` is even, then $`\hat{\hat f} = f`. For all
$`f` and $`g`, $`\sum_m \hat f(m)g(m) = \sum_m f(m)\hat g(m)`. The formalization states both for
real functions, with the cosine form of the transform. Item (1), Plancherel's identity for
complex functions, is not formalized: the manuscript uses it only in the form of item (3).
:::

:::proof "prop:dft-basic"
Fourier inversion reduces to the orthogonality relation
$`\sum_{k=-q}^{q}\cos(2\pi jk/N) = N\,[N \mid j]`, which Lean proves from the Dirichlet-kernel
identity. For $`|n|, |m| \le q` the product-to-sum formula leaves
$`\tfrac N2([n = m] + [n = -m])`, and evenness gives $`f(m)`. The symmetry exchanges the two
sums.
:::

# Sign uncertainty principle

{blueprint_node "prop:strict-sup"}

:::proof "prop:strict-sup"
The case $`s = +1` is {uses "prop:strict-sup.plus"}[], and the case $`s = -1` is
{uses "prop:strict-sup.minus"}[].
:::

{blueprint_node "prop:strict-sup.prepared"}

{blueprint_node "prop:strict-sup.plus"}

:::proof "prop:strict-sup.plus"
Take $`h_0` from {uses "cite:GoncalvesOliveiraRamos2021.strict-origin"}[] and put
$`\varepsilon = -h_0(0)/2 > 0`. The Gaussian $`e^{-\pi x^2}` is its own Fourier transform, so
$`h = h_0 + \varepsilon e^{-\pi x^2}` satisfies $`\hat h = h` and $`h(0) = h_0(0)/2 < 0`. Since
$`r(h_0) < R`, $`h_0 \ge 0` on $`|x| \ge R`, where therefore $`h \ge \varepsilon e^{-\pi x^2} > 0`.
Schwartz functions are $`O((1+x^2)^{-1})`.
:::

For $`s = -1` the manuscript perturbs the function
$`g(x) = (\sin\pi x/\pi x)^2 - \max(1 - |x|, 0)`.

{blueprint_node "prop:strict-sup.triangle-fourier"}

:::proof "prop:strict-sup.triangle-fourier"
By evenness the transform is $`2\int_0^1 (1 - x)\cos(2\pi x\xi)\,dx`. The antiderivative
$`(1 - x)\sin(2\pi x\xi)/(2\pi\xi) - \cos(2\pi x\xi)/(2\pi\xi)^2` gives
$`(1 - \cos 2\pi\xi)/(2\pi^2\xi^2) = (\sin\pi\xi/\pi\xi)^2`.
:::

{blueprint_node "prop:strict-sup.sinc-fourier"}

:::proof "prop:strict-sup.sinc-fourier"
Fourier inversion for the continuous integrable triangle, whose transform is integrable by
{uses "prop:strict-sup.triangle-fourier"}[], together with evenness.
:::

{blueprint_node "prop:strict-sup.extremal"}

:::proof "prop:strict-sup.extremal"
The function $`g` is continuous, even and integrable, and
$`\hat g = \max(1 - |x|, 0) - (\sin\pi x/\pi x)^2 = -g` by
{uses "prop:strict-sup.triangle-fourier"}[] and {uses "prop:strict-sup.sinc-fourier"}[]. The
triangle vanishes on $`|x| \ge 1`, so $`g \ge 0` there; also $`g(0) = 0`, and $`g(3/2) > 0`.
:::

{blueprint_node "prop:strict-sup.averaging"}

:::proof "prop:strict-sup.averaging"
As in the proof of Proposition 3 of Gonçalves–Oliveira e Silva–Ramos 2021, average translates.
The Fourier transform interchanges the pair of translates $`g(x - a) + g(x + a)` and the cosine
multiple $`2\cos(2\pi ax)g(x)`, with a minus sign, so $`\hat H = -H`. Since $`g(0) = 0`,
$`H(0) = 2g(a) > 0`, and every summand is nonnegative when $`|x| \ge 1 + a`. The Gaussian
transform gives $`\hat\psi = -\psi`; moreover $`\psi(0) = -1`, and $`\psi > 0` on $`|x| \ge 1`
because $`e^{15\pi x^2/4} > 2` there. With $`a < R - 1`, the function $`H + g(a)\psi` takes the
value $`g(a) > 0` at the origin and is positive on $`|x| \ge R`.
:::

{blueprint_node "prop:strict-sup.minus"}

:::proof "prop:strict-sup.minus"
By {uses "cite:GoncalvesOliveiraRamos2023.minus-lower"}[], $`R > \mathrm A_-(1) \ge 1`. Apply
{uses "prop:strict-sup.averaging"}[] to the function $`g` of {uses "prop:strict-sup.extremal"}[]:
$`g(0) = 0`, $`g \ge 0` on $`|x| \ge 1`, and $`g(x) = x - \tfrac{\pi^2}{3}x^2 + O(x^4) > 0` for
small $`x > 0`.
:::

{blueprint_node "prop:eigen-reduction"}

:::proof "prop:eigen-reduction"
If $`f \in \mathscr A_s^{\mathrm{disc}}(q)` has $`k_s(f) \le k`, then $`p = (f + s\hat f)/2` is
real and even, $`\hat p = sp` by {uses "prop:dft-basic"}[], $`sp(0) \le 0`, $`p(q) \ge 1`, and
$`p(n) \ge 0` for $`k \le |n| \le q`. Conversely, for $`f` as in the second condition, $`f/f(q)`
lies in $`\mathscr A_s^{\mathrm{disc}}(q)`, since $`s\hat f = f` and $`\hat f(0) = sf(0) \le 0`.
:::
