import Verso
import VersoManual
import VersoBlueprint
import SignUncertainty.Discrete.UniformMinus.Main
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

:::group "grp:summation"
4 Summation formula and the exact constant
:::

{blueprint_node "prop:neg-upper"}

:::proof "prop:neg-upper" (parent := "grp:summation")
This is {uses "prop:neg-upper.tent"}[].
:::

{blueprint_node "prop:neg-upper.tent"}

:::proof "prop:neg-upper.tent" (parent := "grp:summation")
Since $`q \ge 3`, $`N \le q^2` and so $`\ell \le q`. The value $`f_0(n)` is the number of pairs
$`(a, b) \in \{0, \ldots, \ell - 1\}^2` with $`a - b = n`, so expanding the square gives
$`\hat f_0(n) = N^{-1/2}\bigl|\sum_{j=0}^{\ell-1}e^{2\pi ijn/N}\bigr|^2 \ge 0`.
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

:::proof "eqn:t-mod-inv.exists" (parent := "grp:summation")
Since $`\kappa < \sqrt N`, $`\kappa^2 < N`, and $`N \ge 7` gives $`\kappa \ge 2`. The quotients
$`N_0 = N/g` and $`\kappa_0 = \kappa/g` are coprime, so Bézout's identity gives $`t` with
$`t\kappa_0 \equiv -1 \pmod{N_0}`.
:::

The manuscript identifies $`L` with the polynomial $`L_0` of Bachoc, Pêcher and Thiéry, by the
proof of their Lemma 3.6, and cites them for parts (2) and (3) of Lemma 4.3. The formalization
follows their proofs of (14) and of Lemma 3.7, with $`(k, d) = (N_0, \kappa_0)`. Both apply to the
product (4.3) as it stands: their proof of Lemma 3.7 writes the roots as
$`T_s(x) = \cos(s\theta)` with $`x = \cos\theta`, $`\theta = 2\pi t/N_0`, their (15), and the roots
of $`j` and $`\kappa_0 - j` are adjacent vertex cosines in either form. So the formalization needs
neither the floor indices $`\lfloor jN_0/\kappa_0\rfloor` nor the identification.

{blueprint_node "eqn:BPT-Lpoly"}

:::lemma_ "lem:bpt-polynomial" (lean := "SignUncertainty.UniformMinus.cosPoly_cos_eq_zero, SignUncertainty.UniformMinus.cosPoly_nonneg, SignUncertainty.UniformMinus.cosPoly_cos_pos, SignUncertainty.UniformMinus.cosPoly_cos_eq_sum, SignUncertainty.UniformMinus.mu_nonneg") (autoDeps := true)
*Lemma 4.3.* (1) $`L(\cos\theta_k) = 0` for $`1 \le |k| < \kappa_0`.
(2) $`L(\cos(2\pi j/N_0)) \ge 0` for every $`j \in \mathbb Z`, and $`L(\cos\theta_k) > 0` for
$`\kappa_0 \le k < N_0/2`.
(3) $`L(\cos\theta) = \sum_{|m| < \kappa_0}\mu_m e^{im\theta}` for some real numbers
$`\mu_m \ge 0`.
In the formalization the sum in (3) runs over $`|m| \le \kappa_0`, with $`\mu_{\pm\kappa_0} = 0`.
:::

:::proof "lem:bpt-polynomial" (parent := "grp:summation")
(1) The factor with $`j = |k|` vanishes, since cosine is even.

(2) The first assertion is equation (14) of Bachoc–Pêcher–Thiéry, proved by their argument. The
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

(3) The manuscript cites equation (11) and Lemma 3.7 of Bachoc–Pêcher–Thiéry, with
$`\mu_0 = \lambda_0` and $`\mu_{\pm m} = \lambda_m/2` for the Chebyshev coefficients
$`\lambda_m`. The formalization follows their proof of Lemma 3.7, with $`\theta = 2\pi t/N_0` and
$`X = e^{i\theta}`, so that the roots of $`L` are $`\cos(s\theta) = \cos\theta_s`.
With $`2y = Y + 1/Y`, their (17) reads
$$`\prod_{s=1}^{\kappa_0 - 1}(Y - X^s)(Y - X^{-s})
= Y^{\kappa_0 - 1}\sum_{|\ell| < \kappa_0}Q'_\ell Y^\ell,\qquad Q'_{-\ell} = Q'_\ell,`
and $`L(\cos\varphi) = \sum_m \mu_m e^{im\varphi}` with $`\mu_m = Q'_m/c`, where
$`c = 2^{\kappa_0 - 1}\prod_{s=1}^{\kappa_0 - 1}(1 - \cos(s\theta)) > 0`. The symmetry holds
because reversing the coefficients of $`\prod_s(1 - X^sY)` gives
$`\prod_s(-X^s)\cdot\prod_s(1 - X^{-s}Y)`. Multiplying (17) by
$`Y - 1` gives $`P(Y) = \prod_{|s| < \kappa_0}(Y - X^s) = \sum_j C_jY^j` with
$`C_j = Q'_{j - \kappa_0} - Q'_{j - \kappa_0 + 1}`, their (19)–(20). Substituting $`XY` for $`Y`
shifts the roots, and comparing coefficients gives their (21)–(22):
$$`(X^j - 1)C_j = (X^{j - \kappa_0} - X^{\kappa_0})C_{j-1},\qquad
C_j\sin(j\theta/2) = \sin((j/2 - \kappa_0)\theta)\,C_{j-1}.`
For $`1 \le j \le \kappa_0 - 1`, the two sines have the same sign, by their computation: with
$`t\kappa_0 + 1 = N_0v` and $`jv = \kappa_0n + e`, $`0 < e < \kappa_0`,
$`j\theta/2 = n\pi + \pi(eN_0 - j)/(\kappa_0N_0)` and
$`(j/2 - \kappa_0)\theta = (n - 2v)\pi + \pi(eN_0 - j + 2\kappa_0)/(\kappa_0N_0)`, and both
fractions lie in $`(0, 1)`. Since $`C_0 = P(0) = -1`, induction on $`j` gives $`C_j < 0` for
$`0 \le j \le \kappa_0 - 1`. By the symmetry,
$`Q'_{\ell - 1} - Q'_\ell = Q'_{-\ell + 1} - Q'_{-\ell} = -C_{\kappa_0 - \ell} > 0` for
$`1 \le \ell \le \kappa_0 - 1`, and $`Q'_{\kappa_0 - 1} = Q'_{-(\kappa_0 - 1)} = -C_0 = 1`. This is
their (18), $`Q'_0 \ge Q'_1 \ge \dots \ge Q'_{\kappa_0 - 1} = 1`. So $`Q'_m \ge 1` for
$`|m| < \kappa_0` and $`\mu_m \ge 0`.
:::

# The construction

Put $`A = \cos(\pi/N_0)`, $`B = \cos(\pi/N)`, $`U(\theta) = 2(1 + B\cos\theta)L(\cos\theta)` and
$`R(\theta) = (A - \cos(\theta + \pi/N_0))L(\cos\theta)`. The function $`b` lives on the classes
$`0` and $`\pm r` modulo $`g`, and the endpoint $`q = r + g(N_0 - 1)/2` lies in the class of $`r`.

{blueprint_node "eqn:b-general"}

{blueprint_node "lem:class-lift"}

:::proof "lem:class-lift" (parent := "grp:summation")
By linearity it suffices to treat one mode $`e^{im\theta}`. Only the points $`u + gk` with
$`0 \le k < N_0` contribute, so the transform at $`n` is
$`N^{-1/2}e^{-2\pi iun/N}\sum_{k=0}^{N_0 - 1}e^{-2\pi i(mt + n)k/N_0}`, a geometric sum over
the $`N_0`-th roots of unity: it is $`N_0` if $`N_0 \mid mt + n` and $`0` otherwise.
:::

{blueprint_node "prop:a-general-valid.fourier"}

:::proof "prop:a-general-valid.fourier" (parent := "grp:summation")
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

:::proof "prop:a-general-valid.mode-gap" (parent := "grp:summation")
From $`\kappa^2 < N`, $`\kappa = g\kappa_0` and $`N = gN_0`, $`\kappa\kappa_0 < N_0`. After
reflecting $`n` and $`m`, let $`2 \le n < \kappa`. Then
$`\kappa_0 < \kappa_0 n \le \kappa_0(\kappa - 1) < N_0 - \kappa_0`, so $`m - \kappa_0 n` lies
strictly between $`-N_0` and $`0` whenever $`|m| \le \kappa_0`.
:::

{blueprint_node "prop:a-general-valid.cancellation"}

:::proof "prop:a-general-valid.cancellation" (parent := "grp:summation")
Since $`\mu_{\kappa_0} = \mu_{\kappa_0 + 1} = 0`, only
$`(B - \cos(\phi_1 - \delta))\mu_{\kappa_0 - 1}` remains, and
$`\phi_1 - \delta = \pi(2r - g)/N = -\pi/N` because $`\delta = \pi/N_0 = \pi g/N` and
$`2r = g - 1`.
:::

:::proposition "prop:a-general-valid" (lean := "SignUncertainty.UniformMinus.seed_nonneg, SignUncertainty.UniformMinus.dft_seed_nonneg, SignUncertainty.UniformMinus.seed_eq_zero, SignUncertainty.UniformMinus.dft_seed_eq_zero, SignUncertainty.UniformMinus.seed_endpoint_pos") (autoDeps := true)
*Proposition 4.5.* The functions $`b` and $`\hat b` are nonnegative and vanish at
$`1 \le |n| < \kappa`, and $`b(q) > 0`. Consequently $`a = b + \hat b` satisfies $`\hat a = a`,
$`a \ge 0`, $`a(m) = 0` for $`1 \le |m| \le \kappa - 1`, and $`a(\pm q) > 0`. The formalization
derives the properties of $`a` in the proof of Theorem 1.3.
:::

:::proof "prop:a-general-valid" (parent := "grp:summation")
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

:::proof "thm:summation-neg-one-general" (parent := "grp:main")
Take the data of {uses "eqn:t-mod-inv.exists"}[] and $`a = b + \hat b`. By
{uses "prop:a-general-valid"}[] and {uses "prop:dft-basic"}[], $`a` satisfies the hypotheses of
{uses "thm:summation-neg-one-general.certificate"}[] with $`k = \kappa`.
:::

{blueprint_node "thm:summation-neg-one-general.certificate"}

:::proof "thm:summation-neg-one-general.certificate" (parent := "grp:main")
By {uses "prop:dft-basic"}[] and $`\hat w = w`,
$`\sum_m w(m)\hat f(m) = \sum_m \hat w(m)f(m) = \sum_m w(m)f(m)`. Combine the terms at $`\pm m`,
using that $`w` and $`f` are even; the terms with $`1 \le m < k` vanish. Evaluating $`\hat w = w`
at $`0` gives $`w(0) = N^{-1/2}\sum_m w(m) \ge N^{-1/2}w(q) > 0`, so one may divide by $`w(0)`.
:::

:::proof "thm:negdiscexact" (parent := "grp:main")
The lower bound is {uses "thm:negdiscexact.lower"}[], and {uses "prop:neg-upper"}[] gives the
upper bound.
:::

{blueprint_node "thm:negdiscexact.summation"}

:::proof "thm:negdiscexact.summation" (parent := "grp:main")
By {uses "prop:eigen-reduction"}[] a function in $`\mathscr A_-^{\mathrm{disc}}(q)` with
$`k_-(\cdot) \le k` gives an even $`f` with $`\hat f = -f`,
$`f(0) \ge 0`, $`f(q) > 0`, and $`f(n) \ge 0` for $`k \le |n| \le q`. Substituting $`\hat f = -f`
into the summation formula shows that its left side vanishes. Every term on the left is
nonnegative, and the term $`2a(q)f(q)` is positive, a contradiction.
:::

{blueprint_node "thm:negdiscexact.lower"}

:::proof "thm:negdiscexact.lower" (parent := "grp:main")
Apply {uses "thm:negdiscexact.summation"}[] to {uses "thm:summation-neg-one-general"}[].
:::
