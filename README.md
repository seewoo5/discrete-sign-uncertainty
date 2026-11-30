# Discrete sign uncertainty constants

This repository contains the Lean 4 formalization of the paper *Discrete sign uncertainty
constants* by Seewoo Lee, with a [Verso blueprint](https://github.com/leanprover/verso-blueprint)
that follows the paper statement by statement, and
[Comparator](https://github.com/leanprover/comparator) challenges for its three main theorems.

For $N = 2q+1$, Gonçalves, Oliveira e Silva and Ramos defined the discrete sign uncertainty
constant $\mathrm{A}_s^{\mathrm{disc}}(q)$, for $s = \pm 1$, as the least $k$ such that some
admissible function $f$ on $\mathbb{Z}/N\mathbb{Z}$ has $f(n) \ge 0$ and $s\widehat{f}(n) \ge 0$
for all $k \le \lvert n\rvert \le q$. The paper proves:

- $\mathrm{A}_s^{\mathrm{disc}}(q)/\sqrt{2q+1} \to \mathrm{A}_s(1)$ as $q \to \infty$, for
  $s = \pm 1$ (Theorem 1.1, the limit in Conjecture 3.4 of Gonçalves, Oliveira e Silva and
  Ramos);
- $\mathrm{A}_-^{\mathrm{disc}}(q) = \lceil\sqrt{2q+1}\rceil$ for every $q \ge 3$ (Theorem 1.2,
  which contains their Conjecture 3.7);
- a summation formula with nonnegative coefficients supported on
  $\lceil\sqrt{2q+1}\rceil - 1 \le \lvert m\rvert \le q$, which gives the lower bound in
  Theorem 1.2 (Theorem 1.3).

All three are formalized, together with every result their proofs use, including two results
about the continuous constants $\mathrm{A}_\pm(1)$ that the paper cites.

## Main results

| Paper | Lean declaration | Comparator challenge |
| --- | --- | --- |
| Theorem 1.1 | [`Research.SignUncertainty.conjecture_3_4`](OptimalFunctions/SignUncertainty/Main.lean) | [`Challenge/OptimalFunctions/SignUncertaintyLimit.lean`](Challenge/OptimalFunctions/SignUncertaintyLimit.lean) |
| Theorem 1.2 | [`Research.SignUncertainty.discConst_neg_eq_ceil`](OptimalFunctions/SignUncertainty/Discrete/UniformMinus/Main.lean) | [`Challenge/OptimalFunctions/DiscreteMinusConstant.lean`](Challenge/OptimalFunctions/DiscreteMinusConstant.lean) |
| Theorem 1.3 | [`Research.SignUncertainty.exists_summation_formula`](OptimalFunctions/SignUncertainty/Discrete/UniformMinus/Main.lean) | [`Challenge/OptimalFunctions/MinusSummationFormula.lean`](Challenge/OptimalFunctions/MinusSummationFormula.lean) |

## Layout

| Path | Contents |
| --- | --- |
| `OptimalFunctions.lean`, `OptimalFunctions/` | The formalization (modules `OptimalFunctions.SignUncertainty.*`, declarations in the namespace `Research.SignUncertainty`). `Defs.lean` has the definitions and `Main.lean` Theorem 1.1. The subdirectories are `Discrete/` (finite Fourier analysis, periodization, Appendix A, and Theorems 1.2 and 1.3 in `Discrete/UniformMinus/`), `LowerBound/`, `UpperBound/`, `NegativeSign/` (the case $s=-1$) and `PositiveSign/` (the case $s=1$). |
| `ForMathlib.lean`, `ForMathlib/` | General results intended for Mathlib. `ForMathlib/X/Y.lean` holds lemmas that belong in `Mathlib/X/Y.lean`, or in a new Mathlib file at that path. These files import only Mathlib and each other. |
| `Blueprint.lean`, `Blueprint/Chapters/` | The [Verso blueprint](https://github.com/leanprover/verso-blueprint): one chapter per section of the paper, each statement linked to its Lean declarations. |
| `BlueprintMain.lean` | The site generator that `lake exe vbp build` runs. |
| `Challenge/`, `comparator/` | [Comparator](#comparator) challenges for the main results, and one configuration per challenge. |
| `formalization.yaml` | Metadata in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4 format: sources, main results, how the formalization was produced, and the correspondence between the statements of the paper and the Lean declarations. |

<details><summary>Modules</summary>

| Module | Contents |
| --- | --- |
| [`ForMathlib.Algebra.BigOperators.Intervals`](ForMathlib/Algebra/BigOperators/Intervals.lean) | Sums of periodic functions over a period |
| [`ForMathlib.Algebra.Order.BigOperators.Ring.Finset`](ForMathlib/Algebra/Order/BigOperators/Ring/Finset.lean) | Nonnegativity of a product paired by an involution |
| [`ForMathlib.Algebra.Polynomial.QPochhammer`](ForMathlib/Algebra/Polynomial/QPochhammer.lean) | The polynomial `∏_{j=1}^{d} (1 - ζ^j X)` |
| [`ForMathlib.Analysis.Calculus.ContDiff.Convolution`](ForMathlib/Analysis/Calculus/ContDiff/Convolution.lean) | Iterated derivatives of a convolution in one variable |
| [`ForMathlib.Analysis.Calculus.IteratedDeriv.Defs`](ForMathlib/Analysis/Calculus/IteratedDeriv/Defs.lean) | Support of iterated derivatives |
| [`ForMathlib.Analysis.Distribution.SchwartzSpace.Fourier`](ForMathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean) | The Fourier transform of a Schwartz function applied twice |
| [`ForMathlib.Analysis.Distribution.TemperateGrowth.Convolution`](ForMathlib/Analysis/Distribution/TemperateGrowth/Convolution.lean) | Temperate growth of convolutions |
| [`ForMathlib.Analysis.Fourier.AddCircle`](ForMathlib/Analysis/Fourier/AddCircle.lean) | Analyticity of the Fourier monomials |
| [`ForMathlib.Analysis.Fourier.FourierTransform`](ForMathlib/Analysis/Fourier/FourierTransform.lean) | Elementary properties of the Fourier transform of functions |
| [`ForMathlib.Analysis.Fourier.Inversion`](ForMathlib/Analysis/Fourier/Inversion.lean) | The Fourier transform applied twice |
| [`ForMathlib.Analysis.Fourier.Sinc`](ForMathlib/Analysis/Fourier/Sinc.lean) | The Fourier transform of the triangle function and of `sinc ^ 2` |
| [`ForMathlib.Analysis.Fourier.UncertaintyPrinciple`](ForMathlib/Analysis/Fourier/UncertaintyPrinciple.lean) | Uncertainty principles for the Fourier transform |
| [`ForMathlib.Analysis.InnerProductSpace.WeakSeqCompact`](ForMathlib/Analysis/InnerProductSpace/WeakSeqCompact.lean) | Weak sequential compactness of bounded sets in a separable Hilbert space |
| [`ForMathlib.Analysis.SpecialFunctions.Trigonometric.Basic`](ForMathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean) | Cosines at the vertices of a regular polygon |
| [`ForMathlib.Analysis.SpecialFunctions.Trigonometric.Complex`](ForMathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean) | Equal vertex cosines and a factorization of `cos θ - cos φ` |
| [`ForMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc`](ForMathlib/Analysis/SpecialFunctions/Trigonometric/Sinc.lean) | Further properties of the sinc function |
| [`ForMathlib.Basic.ENNReal.Basic`](ForMathlib/Basic/ENNReal/Basic.lean) | The fact `(2 : ℝ≥0∞) ≠ ∞` |
| [`ForMathlib.MeasureTheory.Function.L2Space`](ForMathlib/MeasureTheory/Function/L2Space.lean) | The `L²` inner product of `MemLp.toLp` |
| [`ForMathlib.MeasureTheory.Function.LpSeminorm.Indicator`](ForMathlib/MeasureTheory/Function/LpSeminorm/Indicator.lean) | Indicators of bounded functions on sets of finite measure |
| [`ForMathlib.MeasureTheory.Function.SpecialFunctions.Sinc`](ForMathlib/MeasureTheory/Function/SpecialFunctions/Sinc.lean) | Integrability of the square of the sinc function |
| [`ForMathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue`](ForMathlib/MeasureTheory/Integral/IntervalIntegral/MeanValue.lean) | Steffensen's inequality |
| [`ForMathlib.RingTheory.Polynomial.Hermite.Basic`](ForMathlib/RingTheory/Polynomial/Hermite/Basic.lean) | The derivative of a Hermite polynomial and the three-term recurrence |
| [`ForMathlib.RingTheory.Polynomial.Hermite.Fourier`](ForMathlib/RingTheory/Polynomial/Hermite/Fourier.lean) | The Fourier transform of a power times a Gaussian |
| [`ForMathlib.RingTheory.RootsOfUnity.Complex`](ForMathlib/RingTheory/RootsOfUnity/Complex.lean) | Geometric sums of complex roots of unity |
| [`OptimalFunctions`](OptimalFunctions.lean) |  |
| [`OptimalFunctions.SignUncertainty.Defs`](OptimalFunctions/SignUncertainty/Defs.lean) | Sign uncertainty: continuous and discrete constants |
| [`OptimalFunctions.SignUncertainty.Discrete.Certificate`](OptimalFunctions/SignUncertainty/Discrete/Certificate.lean) | Summation certificates for lower bounds on `A₋^disc(q)` |
| [`OptimalFunctions.SignUncertainty.Discrete.DFT`](OptimalFunctions/SignUncertainty/Discrete/DFT.lean) | The even DFT on `ℤ/(2q+1)` |
| [`OptimalFunctions.SignUncertainty.Discrete.Poisson`](OptimalFunctions/SignUncertainty/Discrete/Poisson.lean) | Periodization and the Poisson identity `D_N P_N f = P_N f̂` |
| [`OptimalFunctions.SignUncertainty.Discrete.SquareOrder`](OptimalFunctions/SignUncertainty/Discrete/SquareOrder.lean) | Conjecture 3.7: `A₋^disc((ℓ² - 1)/2) = ℓ` for odd `ℓ ≥ 3` |
| [`OptimalFunctions.SignUncertainty.Discrete.Tent`](OptimalFunctions/SignUncertainty/Discrete/Tent.lean) | Negative sign: the tent witness `A₋^disc(q) ≤ ⌈√(2q+1)⌉` |
| [`OptimalFunctions.SignUncertainty.Discrete.UniformMinus.ClassLift`](OptimalFunctions/SignUncertainty/Discrete/UniformMinus/ClassLift.lean) | The DFT of quotient trigonometric polynomials lifted to residue classes |
| [`OptimalFunctions.SignUncertainty.Discrete.UniformMinus.Coefficients`](OptimalFunctions/SignUncertainty/Discrete/UniformMinus/Coefficients.lean) | The exponential coefficients `μ_m` of the quotient cosine polynomial |
| [`OptimalFunctions.SignUncertainty.Discrete.UniformMinus.CosinePoly`](OptimalFunctions/SignUncertainty/Discrete/UniformMinus/CosinePoly.lean) | The quotient cosine polynomial `L` and its sampled values |
| [`OptimalFunctions.SignUncertainty.Discrete.UniformMinus.Fourier`](OptimalFunctions/SignUncertainty/Discrete/UniformMinus/Fourier.lean) | The Fourier transform of the seed |
| [`OptimalFunctions.SignUncertainty.Discrete.UniformMinus.Main`](OptimalFunctions/SignUncertainty/Discrete/UniformMinus/Main.lean) | `A₋^disc(q) = ⌈√(2q+1)⌉` for every `q ≥ 3` |
| [`OptimalFunctions.SignUncertainty.Discrete.UniformMinus.Params`](OptimalFunctions/SignUncertainty/Discrete/UniformMinus/Params.lean) | Uniform minus construction: parameters and residue arithmetic |
| [`OptimalFunctions.SignUncertainty.Discrete.UniformMinus.Seed`](OptimalFunctions/SignUncertainty/Discrete/UniformMinus/Seed.lean) | The seed `b` of the uniform construction and its spatial properties |
| [`OptimalFunctions.SignUncertainty.LowerBound.Compactness`](OptimalFunctions/SignUncertainty/LowerBound/Compactness.lean) | Compactness and the nonzero limit: `A_s(1) ≤ liminf A_s^disc(q)/√(2q+1)` |
| [`OptimalFunctions.SignUncertainty.LowerBound.Staircase`](OptimalFunctions/SignUncertainty/LowerBound/Staircase.lean) | The staircase interpolation and its exact identities |
| [`OptimalFunctions.SignUncertainty.LowerBound.WeakFourier`](OptimalFunctions/SignUncertainty/LowerBound/WeakFourier.lean) | Fourier compatibility of the staircase in the weak sense |
| [`OptimalFunctions.SignUncertainty.LowerBound.WeakLimit`](OptimalFunctions/SignUncertainty/LowerBound/WeakLimit.lean) | Weak sequential compactness in `L²(ℝ)` |
| [`OptimalFunctions.SignUncertainty.Main`](OptimalFunctions/SignUncertainty/Main.lean) | The limiting assertion of Conjecture 3.4 |
| [`OptimalFunctions.SignUncertainty.NegativeSign.MinusLower`](OptimalFunctions/SignUncertainty/NegativeSign/MinusLower.lean) | The smoothed Poisson argument: `r(f) r(-f̂) < 1` forces compact support |
| [`OptimalFunctions.SignUncertainty.NegativeSign.MinusPrepared`](OptimalFunctions/SignUncertainty/NegativeSign/MinusPrepared.lean) | Prepared functions for the negative sign |
| [`OptimalFunctions.SignUncertainty.NegativeSign.MinusValue`](OptimalFunctions/SignUncertainty/NegativeSign/MinusValue.lean) | The value `A₋(1) = 1` |
| [`OptimalFunctions.SignUncertainty.NegativeSign.Triangle`](OptimalFunctions/SignUncertainty/NegativeSign/Triangle.lean) | The triangle and its Fourier transform |
| [`OptimalFunctions.SignUncertainty.NegativeSign.Uniqueness`](OptimalFunctions/SignUncertainty/NegativeSign/Uniqueness.lean) | A function and its Fourier transform cannot both vanish near infinity |
| [`OptimalFunctions.SignUncertainty.PositiveSign.Hermite`](OptimalFunctions/SignUncertainty/PositiveSign/Hermite.lean) | An explicit upper bound `A₊(1) ≤ 0.595` |
| [`OptimalFunctions.SignUncertainty.PositiveSign.Minimizer`](OptimalFunctions/SignUncertainty/PositiveSign/Minimizer.lean) | Existence of a minimizer for `A₊(1)` |
| [`OptimalFunctions.SignUncertainty.PositiveSign.Regularity`](OptimalFunctions/SignUncertainty/PositiveSign/Regularity.lean) | The strict-origin Schwartz approximation |
| [`OptimalFunctions.SignUncertainty.PositiveSign.StepOne.Bathtub`](OptimalFunctions/SignUncertainty/PositiveSign/StepOne/Bathtub.lean) | Bathtub inequalities |
| [`OptimalFunctions.SignUncertainty.PositiveSign.StepOne.Moment`](OptimalFunctions/SignUncertainty/PositiveSign/StepOne/Moment.lean) | The second-moment lemma |
| [`OptimalFunctions.SignUncertainty.PositiveSign.StepOne.Origin`](OptimalFunctions/SignUncertainty/PositiveSign/StepOne/Origin.lean) | Negativity near the origin |
| [`OptimalFunctions.SignUncertainty.PositiveSign.StepOne.Window`](OptimalFunctions/SignUncertainty/PositiveSign/StepOne/Window.lean) | A numerical bound for the window integral |
| [`OptimalFunctions.SignUncertainty.PositiveSign.StrictOrigin`](OptimalFunctions/SignUncertainty/PositiveSign/StrictOrigin.lean) | From negativity near the origin to Schwartz strict-origin functions |
| [`OptimalFunctions.SignUncertainty.UpperBound.Prepared`](OptimalFunctions/SignUncertainty/UpperBound/Prepared.lean) | Prepared functions |
| [`OptimalFunctions.SignUncertainty.UpperBound.Upper`](OptimalFunctions/SignUncertainty/UpperBound/Upper.lean) | The upper bound `limsup A_s^disc(q)/√(2q+1) ≤ A_s(1)`, for both signs |

</details>

## Building

[elan](https://github.com/leanprover/elan) installs the pinned toolchain (Lean `v4.35.0`). From the root of this repository, run

```bash
lake exe cache get
```

```bash
lake build
```

`lake exe cache get` downloads prebuilt Mathlib files, so `lake build` compiles only Verso and this project.

## Blueprint

```bash
lake exe vbp build --serve
```

This builds the blueprint in `_out/site/html-multi/` and serves it on this computer. `lake exe vbp build` builds it without serving.

## Comparator

[Comparator](https://github.com/leanprover/comparator) checks a theorem without trusting the files that prove it. It checks that the formalization proves exactly the statement recorded in a challenge file, that the proof uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`, and that a fresh run of the Lean kernel accepts the proof term. A challenge file imports only Mathlib and restates the definitions its statement uses, copied from the formalization. Comparator checks that the formalization's definitions are identical, so each statement can be read in one file.

Each challenge `Challenge/<name>.lean` has its configuration `comparator/<name>.json`. `lean_lib Challenge` is not a default target, since its theorems are all `sorry`.

Comparator must be built with the same Lean version as this project, because `lean4export` reads the project's `.olean` files. The commit below is Comparator's `v4.35.0` tag. Check it out outside this repository:

```bash
git clone https://github.com/leanprover/comparator ../comparator-tool
git -C ../comparator-tool checkout e3dcf3083fc53d44b27a4431fabf7d43181583f5
(cd ../comparator-tool && lake build lean4export comparator)
```

Then, from the root of this repository, run one challenge at a time:

```bash
TOOL=$(realpath ../comparator-tool)
COMPARATOR_LANDRUN=$TOOL/scripts/fake-landrun.sh \
COMPARATOR_LEAN4EXPORT=$TOOL/.lake/packages/lean4export/.lake/build/bin/lean4export \
  lake env "$TOOL/.lake/build/bin/comparator" comparator/OptimalFunctions/SignUncertaintyLimit.json
```

A successful run ends with `Your solution is okay!`. `fake-landrun.sh` runs the builds without a sandbox, which suffices for checking proofs you trust. To check proofs you do not trust, use [landrun](https://github.com/Zouuup/landrun) on Linux, as described in Comparator's README.

## About this repository

The formalization is developed in the author's research repository, together with the paper, and
exported here by a script. Changes are made there.
