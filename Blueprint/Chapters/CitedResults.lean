import Verso
import VersoManual
import VersoBlueprint
import SignUncertainty.Main
open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Cited results proved in the formalization" =>

The manuscript cites two results about the continuous problem, both in the proof of
{bpref "prop:strict-sup"}[Proposition 2.4]. The formalization proves them; their labels start with
`cite:` and the bibliography key of the source.

# The strict-origin approximation

:::group "grp:cite-2021"
5.1 Cited: the strict-origin approximation (Gonçalves–Oliveira e Silva–Ramos 2021)
:::

For $`s = +1` the manuscript cites §2.2 (Lemma 4 and (2.14)) of Gonçalves, Oliveira e Silva and
Ramos, _On regularity and mass concentration phenomena for the sign uncertainty principle_,
J. Geom. Anal. 31 (2021) (arXiv:2003.10765v2), called Gonçalves–Oliveira e Silva–Ramos 2021
below. The formalization follows its §2.1 (Step 1) and §2.2 (Proposition 3 and Lemma 4),
together with the existence of minimizers and an upper bound for $`\mathrm A_+(1)` that it cites
from Gonçalves, Oliveira e Silva and Steinerberger (2017). In this section, section, statement
and equation numbers are those of Gonçalves–Oliveira e Silva–Ramos 2021, not of the manuscript.

{blueprint_node "cite:GoncalvesOliveiraRamos2021.minimizer"}

:::proof "cite:GoncalvesOliveiraRamos2021.minimizer" (parent := "grp:cite-2021")
A minimizing sequence of $`L^1`-normalized self-dual functions, with radii decreasing to
$`\mathrm A_+(1)`, is bounded in $`L^2`. A weak limit is even, integrable and self-dual, has
$`\int F \le 0` and the tail sign, and is nonzero: otherwise the mass would concentrate on a
bounded interval, where the self-dual functions tend to zero uniformly. Compare
{uses "prop:lim-lowerbound.limit"}[].
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2021.hermite-bound"}

:::proof "cite:GoncalvesOliveiraRamos2021.hermite-bound" (parent := "grp:cite-2021")
An explicit combination of the self-dual Hermite functions
$`h_{4k}(x) = H_{4k}(\sqrt{2\pi}x)\,e^{-\pi x^2}`, $`k = 0, \ldots, 3`, of degree $`6` in
$`u = 2\pi x^2`, vanishes at the origin and is nonnegative on $`|x| \ge 0.595`. Self-duality
follows from a Hermite recursion and a polynomial identity; positivity follows from exact
Bernstein certificates on two intervals and positive shifted coefficients beyond them.
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2021.moment"}

:::proof "cite:GoncalvesOliveiraRamos2021.moment" (parent := "grp:cite-2021")
For small $`x > 0`, $`0 \ge f(0) - f(x) = \int f(y)(1 - \cos 2\pi xy)\,dy`. The kernel
$`(1 - \cos 2\pi xy)/x^2` tends to $`2\pi^2 y^2`; dominated convergence applies on a bounded
interval, and Fatou's lemma applies where $`f \ge 0`.
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2021.bathtub-upper"}

:::proof "cite:GoncalvesOliveiraRamos2021.bathtub-upper" (parent := "grp:cite-2021")
With $`c = b - m`, the function $`h - \mathbf 1_{[c,b]}` is $`\ge 0` left of $`c`, $`\le 0` right
of $`c`, and has integral zero; integrate it against $`w - w(c)`.
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2021.bathtub-lower"}

:::proof "cite:GoncalvesOliveiraRamos2021.bathtub-lower" (parent := "grp:cite-2021")
The same argument with $`c = a + m` and $`h - \mathbf 1_{[a,c]}`.
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2021.bathtub-lower-ioi"}

:::proof "cite:GoncalvesOliveiraRamos2021.bathtub-lower-ioi" (parent := "grp:cite-2021")
The same argument on the half-line.
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2021.window"}

:::proof "cite:GoncalvesOliveiraRamos2021.window" (parent := "grp:cite-2021")
Bound $`1 - \cos t \le t^2/2 - t^4/24 + t^6/720` and integrate the resulting polynomial exactly,
using $`3.1415 < \pi < 3.1416`; the result is about $`0.1208` at $`r = 0.595`.
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2021.origin-negativity"}

:::proof "cite:GoncalvesOliveiraRamos2021.origin-negativity" (parent := "grp:cite-2021")
Suppose $`f \ge 0` on $`(0, \varepsilon)`. Then {uses "cite:GoncalvesOliveiraRamos2021.moment"}[]
gives $`\int y^2 f \le 0`. Here $`\|f\|_\infty \le 1`, $`\int_0^\infty f_\pm = 1/4`, and the
negative part lies in $`[-r, r]`, so $`r \ge 1/4`. With $`\sigma = \int_0^r f_+`, the bathtub
inequalities ({uses "cite:GoncalvesOliveiraRamos2021.bathtub-upper"}[],
{uses "cite:GoncalvesOliveiraRamos2021.bathtub-lower"}[],
{uses "cite:GoncalvesOliveiraRamos2021.bathtub-lower-ioi"}[]) give
$`(r + \tfrac14)\,\sigma\,(r + \tfrac14 - \sigma) \ge r/8`. Lemma 2 of
Gonçalves–Oliveira e Silva–Ramos 2021, $`f_+(x) \le 2\int_{r-1/4}^{r}(1 - \cos 2\pi xy)\,dy` on
$`[0, r]`, and the superlevel estimate
$`|\{f \ge 0\} \cap [0, r]| \le r - \tfrac14` give $`\sigma \le 0.121` by
{uses "cite:GoncalvesOliveiraRamos2021.window"}[], which contradicts the previous inequality when
$`\tfrac14 \le r \le 0.595`.
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2021.strict-origin-schwartz"}

:::proof "cite:GoncalvesOliveiraRamos2021.strict-origin-schwartz" (parent := "grp:cite-2021")
Take $`x_0 > 0` small with $`F(x_0) < 0`. The function
$`H = F(\cdot - x_0) + F(\cdot + x_0) + 2F + (2 + 2\cos(2\pi x_0\,\cdot))F` is self-dual, with
$`H(0) < 0` and $`H \ge 0` on $`|x| \ge r + x_0` (Proposition 3 of
Gonçalves–Oliveira e Silva–Ramos 2021). For a smooth bump $`\psi \ge 0` supported in
$`[-\delta, \delta]`, put $`\varphi = \psi * \psi`, $`g = H * \varphi` and $`u = g\hat\varphi`.
Then $`h = u + \hat u` is a Schwartz self-dual function with $`h(0) < 0` and $`h \ge 0` on
$`|x| \ge r + x_0 + 2\delta` (Lemma 4 of Gonçalves–Oliveira e Silva–Ramos 2021).
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2021.strict-origin"}

:::proof "cite:GoncalvesOliveiraRamos2021.strict-origin" (parent := "grp:cite-2021")
Take the minimizer $`F` of {uses "cite:GoncalvesOliveiraRamos2021.minimizer"}[]. If $`F(0) < 0`,
then $`F` is negative near the origin by continuity. If $`F(0) = 0`, then
{uses "cite:GoncalvesOliveiraRamos2021.origin-negativity"}[] applies, because
$`r(F) = \mathrm A_+(1) \le 0.595` by {uses "cite:GoncalvesOliveiraRamos2021.hermite-bound"}[].
Then apply {uses "cite:GoncalvesOliveiraRamos2021.strict-origin-schwartz"}[].
:::

# The value of the constant for the minus sign

:::group "grp:cite-2023"
5.2 Cited: the value of A₋(1) (Gonçalves–Oliveira e Silva–Ramos 2023)
:::

For $`s = -1` the manuscript cites $`1 \le \mathrm A_-(1)` from §1.1 of Gonçalves, Oliveira e
Silva and Ramos, _New sign uncertainty principles_ (arXiv:2003.10771v4). The formalization proves
$`\mathrm A_-(1) = 1` by a smoothed Poisson summation argument, which does not use the discrete
tent bound.

{blueprint_node "cite:GoncalvesOliveiraRamos2023.minus-value.upper"}

:::proof "cite:GoncalvesOliveiraRamos2023.minus-value.upper" (parent := "grp:cite-2023")
The function $`g` of {uses "prop:strict-sup.extremal"}[] is an admissible $`(-1)`-eigenfunction
that is nonnegative on $`|x| \ge 1`, so
$`\mathrm A_-(1) \le \sqrt{r(g)\,r(-\hat g)} = r(g) \le 1`.
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2023.minus-lower.support"}

:::proof "cite:GoncalvesOliveiraRamos2023.minus-lower.support" (parent := "grp:cite-2023")
Choose $`\rho_1 > r(f)` and $`\rho_2 > r(-\hat f)` with $`\rho_1\rho_2 < 1`, and
$`\lambda \in (\rho_1, 1/\rho_2)`. Every nonzero point of $`\lambda\mathbb Z` lies where
$`f \ge 0`, and every nonzero point of $`\lambda^{-1}\mathbb Z` where $`\hat f \le 0`. Poisson
summation for the kernel $`K_\varepsilon(x) = \varepsilon^{-1}K(x/\varepsilon)` on
$`\lambda\mathbb Z`, integrated against $`f`, gives
$`\sum_{|n| \le M}(f * K_\varepsilon)(\lambda n) \le \lambda^{-1}\sum_{|k| \le L}
\hat K(\varepsilon k/\lambda)\hat f(k/\lambda)`, because the dropped terms are $`\ge 0` on the left
and $`\le 0` on the right. As $`\varepsilon \to 0`,
$`0 \le \sum_{|n| \le M} f(\lambda n) \le \lambda^{-1}\sum_{|k| \le L}\hat f(k/\lambda) \le 0`, so
all these samples vanish. As $`\lambda` ranges over $`(\rho_1, 1/\rho_2)`, the points
$`\lambda n` and $`k/\lambda` cover a neighborhood of infinity.
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2023.minus-lower.uniqueness"}

:::proof "cite:GoncalvesOliveiraRamos2023.minus-lower.uniqueness" (parent := "grp:cite-2023")
For $`T > 2X`, Poisson summation on $`T\mathbb Z` writes the $`T`-periodization of $`f` as a
trigonometric polynomial. It vanishes on $`(X, T - X)`, hence everywhere by the identity theorem
for analytic functions, and it equals $`f` on $`(-T/2, T/2)`.
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2023.minus-lower"}

:::proof "cite:GoncalvesOliveiraRamos2023.minus-lower" (parent := "grp:cite-2023")
If $`r(f)\,r(-\hat f) < 1` for some $`f \in \mathscr A_-(1)`, then
{uses "cite:GoncalvesOliveiraRamos2023.minus-lower.support"}[], applied with the triangle kernel
of {uses "prop:strict-sup.triangle-fourier"}[], makes $`f` and $`\hat f` vanish near infinity, so
$`f = 0` by {uses "cite:GoncalvesOliveiraRamos2023.minus-lower.uniqueness"}[], a contradiction.
:::

{blueprint_node "cite:GoncalvesOliveiraRamos2023.minus-value"}

:::proof "cite:GoncalvesOliveiraRamos2023.minus-value" (parent := "grp:cite-2023")
Combine {uses "cite:GoncalvesOliveiraRamos2023.minus-value.upper"}[] and
{uses "cite:GoncalvesOliveiraRamos2023.minus-lower"}[].
:::
