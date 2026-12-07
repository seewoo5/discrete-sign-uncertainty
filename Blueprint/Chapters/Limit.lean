import Verso
import VersoManual
import VersoBlueprint
import SignUncertainty.Main
open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Limit of discrete sign uncertainty principle" =>

This chapter is §3 of the manuscript, the proof of {bpref "thm:limit"}[Theorem 1.1].

# Upper bound and discretization

:::group "grp:upper"
3.1 Upper bound and discretization
:::

{blueprint_node "prop:lim-upperbound"}

:::proof "prop:lim-upperbound" (parent := "grp:upper")
Fix $`R` with $`\mathrm A_s(1) < R < b` and take $`h` from {uses "prop:strict-sup"}[]. By
{uses "prop:lim-upperbound.discretized"}[], for every large $`q` some
$`f \in \mathscr A_s^{\mathrm{disc}}(q)` has $`k_s(f) \le \lceil R\sqrt N\rceil`, so
$`\mathrm A_s^{\mathrm{disc}}(q)/\sqrt N \le R + 1/\sqrt N`, which is below $`b` for large $`q`.
:::

{blueprint_node "eqn:def-discretization"}

{blueprint_node "prop:discretize-fourier-equiv"}

:::proof "prop:discretize-fourier-equiv" (parent := "grp:upper")
Apply the Poisson summation formula (Mathlib's `Real.tsum_eq_tsum_fourier_of_rpow_decay`) to
$`g_n(x) = N^{-1/2}h(x/\sqrt N)e^{-2\pi inx/N}`. Splitting $`k = r + jN` turns
$`\sum_k g_n(k)` into $`\widehat{D_N h}(n)`, and $`\hat g_n(y) = \hat h((n + yN)/\sqrt N)`, so
$`\sum_k \hat g_n(k) = D_N\hat h(n)`. Lean takes real parts, since its transform is the cosine
form.
:::

{blueprint_node "lem:discretize-error-decay"}

:::proof "lem:discretize-error-decay" (parent := "grp:upper")
For $`|n| \le q < N/2` and $`j \ne 0`, $`|n + jN| \ge (|j| - \tfrac12)N`. Hence the term
$`\phi((n + jN)/\sqrt N)` is at most $`C/((|j| - \tfrac12)^2 N)`; sum over $`j \ne 0`.
:::

{blueprint_node "prop:lim-upperbound.discretized"}

:::proof "prop:lim-upperbound.discretized" (parent := "grp:upper")
Put $`u_N = D_N h`. By {uses "prop:discretize-fourier-equiv"}[], $`\hat u_N = su_N`. By
{uses "lem:discretize-error-decay"}[] at $`n = 0`, $`u_N(0) = h(0) + O(N^{-1})`, so
$`su_N(0) < 0` for large $`N`. For $`|n| \le q` the centered representative minimizes
$`|n + jN|` over $`j`, so every term of $`u_N(n)` is positive when $`|n| \ge \lceil R\sqrt N\rceil`;
this includes $`n = q` for large $`N`. Conclude with {uses "prop:eigen-reduction"}[].
:::

# Lower bound and continuous approximation

:::group "grp:lower"
3.2 Lower bound and continuous approximation
:::

{blueprint_node "prop:lim-lowerbound"}

:::proof "prop:lim-lowerbound" (parent := "grp:lower")
Choose $`q_j \to \infty` and functions $`f_j` as in the hypothesis. By
{uses "prop:eigen-reduction"}[] they can be taken to be $`s`-eigenfunctions, rescaled so that
$`F_j = S_{N_j}f_j` has $`\|F_j\|_1 = 1`; then $`F_j \ge 0` on $`|x| \ge R`. By
{uses "prop:lim-lowerbound.limit"}[] some $`F \in \mathscr A_s(1)` satisfies $`\hat F = sF` and
$`F \ge 0` on $`|x| \ge R`, and {uses "prop:lim-lowerbound.eigenfunction-radius"}[] gives
$`\mathrm A_s(1) \le R`.
:::

{blueprint_node "eqn:def-step-function"}

:::lemma_ "lem:step-function-properties" (lean := "SignUncertainty.stair_neg, SignUncertainty.stair_eq_zero, SignUncertainty.integral_abs_stair, SignUncertainty.integral_stair, SignUncertainty.cos_transform_stair") (autoDeps := true)
*Lemma 3.5*, items (1)–(4) and (6). Let $`f : \mathbb Z/N\mathbb Z \to \mathbb R`. If $`f` is
even, so is $`S_N f`. The function $`S_N f` vanishes outside $`[-\sqrt N/2, \sqrt N/2]`. Moreover
$`\|S_N f\|_1 = N^{-1/2}\sum_m |f(m)|`, $`\int S_N f = N^{-1/2}\sum_m f(m) = \hat f(0)`, and
$$`\widehat{S_N f}(y) = \frac{1}{\sqrt N}\,\frac{\sin(\pi y/\sqrt N)}{\pi y/\sqrt N}
\sum_{|m| \le q} f(m)e^{-2\pi imy/\sqrt N},`
so that $`\widehat{S_N f}(n/\sqrt N) = \frac{\sin(\pi n/N)}{\pi n/N}\,\hat f(n)`. Lean proves the
transform in cosine form, multiplied by $`\pi y`, which is the Fourier transform when $`f` is
even; the value at $`n/\sqrt N` is its special case and is not stated separately. Items (5) and
(7) are not formalized. Neither (6) nor (7) is used in the manuscript.
:::

:::proof "lem:step-function-properties" (parent := "grp:lower")
The intervals $`I_{N,m}` are disjoint, of length $`N^{-1/2}`, contained in
$`[-\sqrt N/2, \sqrt N/2]`, and $`I_{N,-m}` is the reflection of $`I_{N,m}`; this gives the
first four statements. For the transform, integrate $`\cos(2\pi xy)` over each $`I_{N,m}`. At
$`y = n/\sqrt N`, Jordan's inequality $`|\sin(\pi n/N)| \ge 2|n|/N` applies because
$`|n|/N < 1/2`.
:::

{blueprint_node "def:good"}

{blueprint_node "lem:schwartz-good"}

:::proof "lem:schwartz-good" (parent := "grp:lower")
As complex functions, $`\phi` and $`\hat\phi` are Schwartz functions. Schwartz functions are
integrable and $`O((1+x^2)^{-1})`, and they are Lipschitz because their derivatives are bounded.
For even $`\phi` the Fourier transform is the cosine transform.
:::

{blueprint_node "lem:step-lipschitz-error"}

:::proof "lem:step-lipschitz-error" (parent := "grp:lower")
On $`I_{N,m}`, $`|\phi(x) - \phi(m/\sqrt N)| \le K|x - m/\sqrt N|`. The manuscript
integrates this over $`I_{N,m}`, which gives $`K/(4N)`; Lean bounds it by its maximum
$`K/(2\sqrt N)`, which gives $`K/(2N)`. Sum with the weights $`|f(m)|`.
:::

{blueprint_node "prop:step-weak-approx-eigenvector"}

:::proof "prop:step-weak-approx-eigenvector" (parent := "grp:lower")
For a good $`\psi` put $`J_N(\psi) = N^{-1/2}\sum_m f(m)D_N\psi(m)`. By
{uses "lem:step-lipschitz-error"}[] and {uses "lem:discretize-error-decay"}[],
$`|\int (S_N f)\psi - J_N(\psi)| \le (K_\psi/(2\sqrt N) + AC_\psi/N)\|S_N f\|_1`. By
{uses "prop:discretize-fourier-equiv"}[], {uses "prop:dft-basic"}[] and $`\hat f = sf`,
$`J_N(\hat\phi) = sJ_N(\phi)`. Apply the estimate to $`\phi` and to $`\hat\phi`.
:::

Lean splits the rest of the proof of Proposition 3.4 into four steps.

:::proposition "prop:lim-lowerbound.weak-compactness" (lean := "InnerProductSpace.exists_tendsto_inner_subseq_of_norm_le") (autoDeps := true)
A step of the proof of Proposition 3.4 (Banach–Alaoglu): a bounded sequence in
$`L^2(\mathbb R)` has a weakly convergent subsequence. Lean proves this for every separable
Hilbert space.
:::

:::proof "prop:lim-lowerbound.weak-compactness" (parent := "grp:lower")
Map the sequence into the weak dual of the separable Hilbert space $`L^2(\mathbb R)` by the Riesz
isomorphism, apply the sequential Banach–Alaoglu theorem `WeakDual.isSeqCompact_closedBall`, and
pull the limit back.
:::

{blueprint_node "prop:lim-lowerbound.nonzero"}

:::proof "prop:lim-lowerbound.nonzero" (parent := "grp:lower")
Suppose $`F_0 = 0` and fix $`I = [-T, T]` with $`T > R + 1`. Since $`F_j \ge 0` off $`I` and
$`\int F_j \le 0`, $`0 \le \int_{I^c}|F_j| \le -\int_I F_j \to 0`, so $`\int_I |F_j| \to 1`. Let
$`x \in I` lie in the interval $`I_{N_j,n}`, and let $`[y]_j` be the center of the interval
containing $`y`. Since $`\hat f_j = sf_j`, the discrete Fourier identity gives
$$`sF_j(x) = \hat f_j(n) = \int F_j(y)\cos(2\pi[x]_j[y]_j)\,dy.`
On $`I` the rounding changes the integrand by at most $`2\pi(T + 1)N_j^{-1/2}|F_j(y)|`, and off
$`I` the integral is at most $`\int_{I^c}|F_j|`. So
$`|F_j(x)| \le |\int_I F_j(y)\cos(2\pi xy)\,dy| + \int_{I^c}|F_j| + 2\pi(T + 1)N_j^{-1/2}`, and
the first term tends to zero by weak convergence, for each fixed $`x`. Hence $`F_j \to 0`
pointwise on $`I`, and since $`|F_j| \le 1`, dominated convergence gives $`\int_I |F_j| \to 0`,
a contradiction.
:::

{blueprint_node "prop:lim-lowerbound.limit"}

:::proof "prop:lim-lowerbound.limit" (parent := "grp:lower")
Since $`\hat f_j = sf_j`, $`|f_j(n)| \le N_j^{-1/2}\sum_m|f_j(m)| = 1`, so
$`\|F_j\|_2^2 \le \|F_j\|_\infty\|F_j\|_1 \le 1`. By
{uses "prop:lim-lowerbound.weak-compactness"}[] a subsequence converges weakly to some
$`F_0 \in L^2(\mathbb R)`; testing with $`\operatorname{sgn}(F_0)\mathbf 1_{[-T,T]}` shows
$`F_0 \in L^1`. For real even $`\phi \in C_c^\infty(\mathbb R)`,
{uses "lem:schwartz-good"}[] and {uses "prop:step-weak-approx-eigenvector"}[] give
$`\int F_0\hat\phi = s\int F_0\phi`; for odd $`\phi` both sides vanish. By Fubini's theorem
$`F = s\hat F_0` satisfies $`\int F\phi = \int F_0\phi` for all test functions, so $`F = F_0`
almost everywhere and $`\hat F = sF`. Testing against $`\mathbf 1_{[-T,T]}` with $`T > R + 1` and
letting $`T \to \infty` gives $`sF(0) = \int F_0 \le 0`; testing against intervals in
$`\{|x| > R\}` gives $`F \ge 0` there, and on $`|x| = R` by continuity. Finally $`F \ne 0` by
{uses "prop:lim-lowerbound.nonzero"}[].
:::

{blueprint_node "prop:lim-lowerbound.eigenfunction-radius"}

:::proof "prop:lim-lowerbound.eigenfunction-radius" (parent := "grp:lower")
Since $`s\hat F = s^2F = F`, both radii equal $`r(F)`, and $`r(F) \le R` because $`F \ge 0` on
$`|x| \ge R`.
:::

# Proof of Theorem 1.1

:::proof "thm:limit" (parent := "grp:main")
Combine {uses "prop:lim-upperbound"}[] and {uses "prop:lim-lowerbound"}[]. In Lean,
$`\mathrm A_s^{\mathrm{disc}}(q)` is $`0` when the class is empty; the construction in the proof
of Proposition 3.1 shows that the class is nonempty for large $`q`, and the lower bound uses this.
:::
