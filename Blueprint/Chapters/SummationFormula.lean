import Verso
import VersoManual
import VersoBlueprint
import OptimalFunctions.SignUncertainty.Discrete.UniformMinus.Main
open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Discrete summation formula and exact uncertainty principle constants" =>

This chapter is §4 of the manuscript, the proofs of {bpref "thm:negdiscexact"}[Theorem 1.2] and
{bpref "thm:summation-neg-one-general"}[Theorem 1.3]. Throughout, $`N = 2q + 1` with $`q \ge 3`
and $`\kappa = \lceil\sqrt N\rceil - 1`, as in (4.1). As in the manuscript, one construction
covers every $`g = \gcd(N, \kappa)`. Remark 4.6 of the manuscript, which derives the case
$`g = 1` directly from the results of Bachoc, Pêcher and Thiéry, has no separate formal
counterpart.

# The upper bound

{blueprint_node "prop:neg-upper"}

:::proof "prop:neg-upper"
This is {uses "prop:neg-upper.tent"}[].
:::

{blueprint_node "prop:neg-upper.tent"}

:::proof "prop:neg-upper.tent"
Since $`q \ge 3`, $`N \le q^2` and so $`\ell \le q`. The value $`f_0(n)` is the number of pairs
$`(i, j) \in \{0, \ldots, \ell - 1\}^2` with $`i - j = n`, so
$`\hat f_0(n) = N^{-1/2}\bigl|\sum_{j=0}^{\ell-1}e^{2\pi ijn/N}\bigr|^2 \ge 0`, a Fejér kernel.
By {uses "prop:dft-basic"}[], $`\hat f = f_0 - \hat f_0 = -f`. At the origin
$`f(0) = \ell^2/\sqrt N - \ell \ge 0`, since $`\ell \ge \sqrt N`. For $`\ell \le |n| \le q`,
$`f_0(n) = 0` and $`f(n) = \hat f_0(n) \ge 0`. Finally $`f(q) = \hat f_0(q) > 0`, since
the geometric sum vanishes only if $`N \mid \ell q`, which is impossible because
$`\gcd(q, N) = 1` and $`0 < \ell < N`. Conclude with {uses "prop:eigen-reduction"}[].
:::

# The polynomial of Bachoc, Pêcher and Thiéry

For $`q \ge 3` put $`g = \gcd(N, \kappa)`, $`N_0 = N/g`, $`\kappa_0 = \kappa/g` and
$`r = (g - 1)/2`, fix $`t` with $`t\kappa_0 \equiv -1 \pmod{N_0}`, and put
$`\theta_k = -2\pi tk/N_0`. The formalization uses only the properties in the next node, never
$`g = \gcd(N, \kappa)` itself.

{blueprint_node "eqn:t-mod-inv"}

{blueprint_node "eqn:t-mod-inv.exists"}

:::proof "eqn:t-mod-inv.exists"
Since $`\kappa < \sqrt N`, $`\kappa^2 < N`, and $`N \ge 7` gives $`\kappa \ge 2`. The quotients
$`N_0 = N/g` and $`\kappa_0 = \kappa/g` are coprime, so Bézout's identity gives $`t` with
$`t\kappa_0 \equiv -1 \pmod{N_0}`.
:::

The manuscript identifies $`L` with the polynomial $`L_0` of Bachoc, Pêcher and Thiéry, by the
proof of their Lemma 3.5, and cites them for parts (2) and (3) of Lemma 4.3. The formalization
proves (2) and (3) directly for the product (4.3), so it needs neither the floor indices
$`\lfloor jN_0/\kappa_0\rfloor` nor the identification.

{blueprint_node "eqn:BPT-Lpoly"}

:::lemma_ "lem:bpt-polynomial" (lean := "Research.SignUncertainty.UniformMinus.cosPoly_cos_eq_zero, Research.SignUncertainty.UniformMinus.cosPoly_nonneg, Research.SignUncertainty.UniformMinus.cosPoly_cos_pos, Research.SignUncertainty.UniformMinus.cosPoly_cos_eq_sum, Research.SignUncertainty.UniformMinus.mu_nonneg") (autoDeps := true)
*Lemma 4.3.* (1) $`L(\cos\theta_k) = 0` for $`1 \le |k| < \kappa_0`.
(2) $`L(\cos(2\pi j/N_0)) \ge 0` for every $`j \in \mathbb Z`, and $`L(\cos\theta_k) > 0` for
$`\kappa_0 \le k < N_0/2`.
(3) $`L(\cos\theta) = \sum_{|m| < \kappa_0}\mu_m e^{im\theta}` for some real numbers
$`\mu_m \ge 0`.
In the formalization the sum in (3) runs over $`|m| \le \kappa_0`, with $`\mu_{\pm\kappa_0} = 0`.
:::

:::proof "lem:bpt-polynomial"
(1) The factor with $`j = |k|` vanishes, since cosine is even.

(2) The first assertion is equation (14) of Bachoc–Pêcher–Thiéry, proved directly. The
denominators $`1 - \cos(2\pi tj/N_0)` are nonnegative, so it suffices to treat the numerator.
Pair the roots of $`j` and $`\kappa_0 - j`: since $`t\kappa_0 \equiv -1`,
$`\cos(2\pi t(\kappa_0 - j)/N_0) = \cos(2\pi(tj + 1)/N_0)`, so the two roots are the cosines of
the adjacent vertices $`tj` and $`tj + 1` of the regular $`N_0`-gon. No vertex cosine lies
strictly between two adjacent ones, so the product of the two factors is nonnegative at every
vertex cosine. For even $`\kappa_0` the unpaired root, at $`j = \kappa_0/2`, is the least vertex
cosine $`-\cos(\pi/N_0)`.
For the second assertion: the congruence $`t\kappa_0 \equiv -1` makes $`t` invertible modulo
$`N_0`, and $`0 < j < \kappa_0 < N_0`, so the denominators are positive. If
$`\cos(2\pi tk/N_0) = \cos(2\pi tj/N_0)`, then $`k \equiv \pm j \pmod{N_0}`, which is impossible
for $`\kappa_0 \le k < N_0/2` and $`1 \le j < \kappa_0`. So the value is nonzero, and it is
nonnegative by the first assertion.

(3) The manuscript cites equation (11) and Lemma 3.6 of Bachoc–Pêcher–Thiéry, with
$`\mu_0 = \lambda_0` and $`\mu_{\pm m} = \lambda_m/2` for the Chebyshev coefficients
$`\lambda_m`. The formalization proves it as follows.
Put $`\zeta = e^{-2\pi it/N_0}` and $`Q(z) = \prod_{j=1}^{\kappa_0 - 1}(1 - \zeta^j z) =
\sum_a \gamma_a z^a`. The factorization
$`2e^{i\theta}(\cos\theta - \cos\varphi) =
(1 - e^{i\varphi}e^{i\theta})(1 - e^{-i\varphi}e^{i\theta})`
gives
$$`P(1)\,L(\cos\theta) = e^{-i(\kappa_0 - 1)\theta}\,Q(e^{i\theta})\,\overline{Q}(e^{i\theta})`
with $`P(1) = 2^{\kappa_0 - 1}\prod_{j=1}^{\kappa_0 - 1}(1 - \cos(2\pi tj/N_0)) > 0`,
so $`\mu_m = P(1)^{-1}\sum_{a + b = m + \kappa_0 - 1}\gamma_a\overline{\gamma_b}`, which is real
and vanishes for $`|m| \ge \kappa_0`. For the signs, the functional equation
$`(1 - \zeta z)Q(\zeta z) = (1 - \zeta^{\kappa_0}z)Q(z)` gives
$`\gamma_m/\gamma_{m-1} = e^{i\pi/N_0}\sin(\pi(\rho_m - 1)/N_0)/\sin(\pi\rho_m/N_0)` with
$`\rho_m = (-tm \bmod N_0)`, so $`\gamma_a = e^{i\pi a/N_0}c_a` with $`c_a \ge 0`. Hence
$`\operatorname{Re}(\gamma_a\overline{\gamma_b}) = c_ac_b\cos(\pi(a - b)/N_0) \ge 0`, since
$`|a - b| < \kappa_0 < N_0/2`.
:::

# The construction

Put $`A = \cos(\pi/N_0)`, $`B = \cos(\pi/N)`, $`U(\theta) = 2(1 + B\cos\theta)L(\cos\theta)` and
$`R(\theta) = (A - \cos(\theta + \pi/N_0))L(\cos\theta)`. The function $`b` lives on the classes
$`0` and $`\pm r` modulo $`g`, and the endpoint $`q = r + g(N_0 - 1)/2` lies in the class of $`r`.

{blueprint_node "eqn:b-general"}

{blueprint_node "lem:class-lift"}

:::proof "lem:class-lift"
By linearity it suffices to treat one mode $`e^{im\theta}`. Only the points $`u + gk` with
$`0 \le k < N_0` contribute, so the transform at $`n` is
$`N^{-1/2}e^{-2\pi iun/N}\sum_{k=0}^{N_0 - 1}e^{-2\pi i(mt + n)k/N_0}`, a geometric sum over
the $`N_0`-th roots of unity: it is $`N_0` if $`N_0 \mid mt + n` and $`0` otherwise.
:::

{blueprint_node "prop:a-general-valid.fourier"}

:::proof "prop:a-general-valid.fourier"
By {uses "lem:bpt-polynomial"}[] (3), $`U(\theta) = \sum_m U_m e^{im\theta}` and
$`R(\theta) = \sum_m R_m e^{im\theta}` with
$$`U_m = 2\mu_m + B(\mu_{m-1} + \mu_{m+1}),\qquad
R_m = A\mu_m - \tfrac12(e^{i\delta}\mu_{m-1} + e^{-i\delta}\mu_{m+1}).`
Apply {uses "lem:class-lift"}[] to each class and take real parts. Since
$`t\kappa_0 \equiv -1`, the condition $`N_0 \mid mt + n` is $`m \equiv \kappa_0 n \pmod{N_0}`.
The central class contributes $`U_m`, the translated class contributes
$`\operatorname{Re}(e^{-i\phi_n}R_m)`, and the reflected class has the same cosine transform.
:::

{blueprint_node "prop:a-general-valid.mode-gap"}

:::proof "prop:a-general-valid.mode-gap"
From $`\kappa^2 < N`, $`\kappa = g\kappa_0` and $`N = gN_0`, $`\kappa\kappa_0 < N_0`. After
reflecting $`n` and $`m`, let $`2 \le n < \kappa`. Then
$`\kappa_0 < \kappa_0 n \le \kappa_0(\kappa - 1) < N_0 - \kappa_0`, so $`m - \kappa_0 n` lies
strictly between $`-N_0` and $`0` whenever $`|m| \le \kappa_0`.
:::

{blueprint_node "prop:a-general-valid.cancellation"}

:::proof "prop:a-general-valid.cancellation"
Since $`\mu_{\kappa_0} = \mu_{\kappa_0 + 1} = 0`, only
$`(B - \cos(\phi_1 - \delta))\mu_{\kappa_0 - 1}` remains, and
$`\phi_1 - \delta = \pi(2r - g)/N = -\pi/N` because $`\delta = \pi/N_0 = \pi g/N` and
$`2r = g - 1`.
:::

:::proposition "prop:a-general-valid" (lean := "Research.SignUncertainty.UniformMinus.seed_nonneg, Research.SignUncertainty.UniformMinus.dft_seed_nonneg, Research.SignUncertainty.UniformMinus.seed_eq_zero, Research.SignUncertainty.UniformMinus.dft_seed_eq_zero, Research.SignUncertainty.UniformMinus.seed_endpoint_pos") (autoDeps := true)
*Proposition 4.5.* The functions $`b` and $`\hat b` are nonnegative and vanish at
$`1 \le |n| < \kappa`, and $`b(q) > 0`. Consequently $`a = b + \hat b` satisfies $`\hat a = a`,
$`a \ge 0`, $`a(m) = 0` for $`1 \le |m| \le \kappa - 1`, and $`a(\pm q) > 0`. The formalization
derives the properties of $`a` in the proof of Theorem 1.3.
:::

:::proof "prop:a-general-valid"
Spatial side. On every class the cosines of the angles are vertex cosines of the $`N_0`-gon, so
$`L(\cos\theta_k) \ge 0` by {uses "lem:bpt-polynomial"}[] (2). The central multiplier
$`2(1 + B\cos\theta_k)` is positive. On the class $`n = r + gk`, $`\theta_k + \pi/N_0` is an odd
multiple of $`\pi/N_0`, so its cosine is at most $`A`, with equality exactly for
$`k \equiv 0, -\kappa_0 \pmod{N_0}`. The zeros at $`1 \le |n| < \kappa` come from
part (1) of the same lemma and from these two points, and $`b(q) > 0` from part (2) at
$`k_* = (N_0 - 1)/2`.
Fourier side. By {uses "prop:a-general-valid.fourier"}[] and part (3) of the lemma,
$`\hat b \ge 0`, since $`2 + 2A\cos\phi_n \ge 0` and $`\phi_n \pm \delta = \pi(2rn \pm g)/N` is an
odd multiple of $`\pi/N`. For $`2 \le |n| < \kappa` no mode contributes by
{uses "prop:a-general-valid.mode-gap"}[], and for $`|n| = 1` the only mode cancels by
{uses "prop:a-general-valid.cancellation"}[].
:::

For $`g = 1` the three terms of $`b` add up to $`2(1 + B)L(\cos(2\pi tn/N))`, which samples the
polynomial of Bachoc, Pêcher and Thiéry along the multiples of $`t`. Remark 4.6 of the manuscript
explains how Proposition 4.5 then follows from their results directly. The formalization proves
only the general statement, which covers $`g = 1`.

# Proofs of Theorems 1.3 and 1.2

:::proof "thm:summation-neg-one-general"
Take the data of {uses "eqn:t-mod-inv.exists"}[] and $`a = b + \hat b`. By
{uses "prop:a-general-valid"}[] and {uses "prop:dft-basic"}[], $`a` satisfies the hypotheses of
{uses "thm:summation-neg-one-general.certificate"}[] with $`k = \kappa`.
:::

{blueprint_node "thm:summation-neg-one-general.certificate"}

:::proof "thm:summation-neg-one-general.certificate"
By {uses "prop:dft-basic"}[] and $`\hat w = w`,
$`\sum_m w(m)\hat f(m) = \sum_m \hat w(m)f(m) = \sum_m w(m)f(m)`. Combine the terms at $`\pm m`,
using that $`w` and $`f` are even; the terms with $`1 \le m < k` vanish. Evaluating $`\hat w = w`
at $`0` gives $`w(0) = N^{-1/2}\sum_m w(m) \ge N^{-1/2}w(q) > 0`, so one may divide by $`w(0)`.
:::

:::proof "thm:negdiscexact"
The lower bound is {uses "thm:negdiscexact.lower"}[], and {uses "prop:neg-upper"}[] gives the
upper bound.
:::

{blueprint_node "thm:negdiscexact.summation"}

:::proof "thm:negdiscexact.summation"
By {uses "prop:eigen-reduction"}[] a function in $`\mathscr A_-^{\mathrm{disc}}(q)` with
$`k_-(\cdot) \le k` gives an even $`f` with $`\hat f = -f`,
$`f(0) \ge 0`, $`f(q) > 0`, and $`f(n) \ge 0` for $`k \le |n| \le q`. Substituting $`\hat f = -f`
into the summation formula shows that its left side vanishes. Every term on the left is
nonnegative, and the term $`2a(q)f(q)` is positive, a contradiction.
:::

{blueprint_node "thm:negdiscexact.lower"}

:::proof "thm:negdiscexact.lower"
Apply {uses "thm:negdiscexact.summation"}[] to {uses "thm:summation-neg-one-general"}[].
:::
