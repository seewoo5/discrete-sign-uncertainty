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
| Theorem 1.1 | [`Research.SignUncertainty.conjecture_3_4`](SignUncertainty/Main.lean) | [`Challenge/SignUncertaintyLimit.lean`](Challenge/SignUncertaintyLimit.lean) |
| Theorem 1.2 | [`Research.SignUncertainty.discConst_neg_eq_ceil`](SignUncertainty/Discrete/UniformMinus/Main.lean) | [`Challenge/DiscreteMinusConstant.lean`](Challenge/DiscreteMinusConstant.lean) |
| Theorem 1.3 | [`Research.SignUncertainty.exists_summation_formula`](SignUncertainty/Discrete/UniformMinus/Main.lean) | [`Challenge/MinusSummationFormula.lean`](Challenge/MinusSummationFormula.lean) |

## Layout

| Path | Contents |
| --- | --- |
| `SignUncertainty.lean`, `SignUncertainty/` | The formalization (modules `SignUncertainty.*`, declarations in the namespace `Research.SignUncertainty`). `SignUncertainty/Defs.lean` has the definitions and `SignUncertainty/Main.lean` Theorem 1.1. The subdirectories are `Discrete/` (finite Fourier analysis, periodization, Appendix A, and Theorems 1.2 and 1.3 in `Discrete/UniformMinus/`), `LowerBound/`, `UpperBound/`, `NegativeSign/` (the case $s=-1$) and `PositiveSign/` (the case $s=1$). |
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
| [`ForMathlib.MeasureTheory.Function.L1Space.Integrable`](ForMathlib/MeasureTheory/Function/L1Space/Integrable.lean) | Integrability of `x ↦ (f x : ℂ)` |
| [`ForMathlib.MeasureTheory.Function.L2Space`](ForMathlib/MeasureTheory/Function/L2Space.lean) | The `L²` inner product of `MemLp.toLp` |
| [`ForMathlib.MeasureTheory.Function.LpSeminorm.Indicator`](ForMathlib/MeasureTheory/Function/LpSeminorm/Indicator.lean) | Indicators of bounded functions on sets of finite measure |
| [`ForMathlib.MeasureTheory.Function.SpecialFunctions.Sinc`](ForMathlib/MeasureTheory/Function/SpecialFunctions/Sinc.lean) | Integrability of the square of the sinc function |
| [`ForMathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue`](ForMathlib/MeasureTheory/Integral/IntervalIntegral/MeanValue.lean) | Steffensen's inequality |
| [`ForMathlib.RingTheory.Polynomial.Hermite.Basic`](ForMathlib/RingTheory/Polynomial/Hermite/Basic.lean) | The derivative of a Hermite polynomial and the three-term recurrence |
| [`ForMathlib.RingTheory.Polynomial.Hermite.Fourier`](ForMathlib/RingTheory/Polynomial/Hermite/Fourier.lean) | The Fourier transform of a power times a Gaussian |
| [`ForMathlib.RingTheory.RootsOfUnity.Complex`](ForMathlib/RingTheory/RootsOfUnity/Complex.lean) | Geometric sums of complex roots of unity |
| [`SignUncertainty`](SignUncertainty.lean) | Imports `SignUncertainty.Main`, `SignUncertainty.Discrete.SquareOrder` and `SignUncertainty.Discrete.UniformMinus.Main`. |
| [`SignUncertainty.Defs`](SignUncertainty/Defs.lean) | Sign uncertainty: continuous and discrete constants |
| [`SignUncertainty.Discrete.Certificate`](SignUncertainty/Discrete/Certificate.lean) | Summation certificates for lower bounds on `A₋^disc(q)` |
| [`SignUncertainty.Discrete.DFT`](SignUncertainty/Discrete/DFT.lean) | The even DFT on `ℤ/(2q+1)` |
| [`SignUncertainty.Discrete.Poisson`](SignUncertainty/Discrete/Poisson.lean) | Periodization and the Poisson identity `D_N P_N f = P_N f̂` |
| [`SignUncertainty.Discrete.SquareOrder`](SignUncertainty/Discrete/SquareOrder.lean) | Conjecture 3.7: `A₋^disc((ℓ² - 1)/2) = ℓ` for odd `ℓ ≥ 3` |
| [`SignUncertainty.Discrete.Tent`](SignUncertainty/Discrete/Tent.lean) | Negative sign: the tent witness `A₋^disc(q) ≤ ⌈√(2q+1)⌉` |
| [`SignUncertainty.Discrete.UniformMinus.ClassLift`](SignUncertainty/Discrete/UniformMinus/ClassLift.lean) | The DFT of quotient trigonometric polynomials lifted to residue classes |
| [`SignUncertainty.Discrete.UniformMinus.Coefficients`](SignUncertainty/Discrete/UniformMinus/Coefficients.lean) | The exponential coefficients `μ_m` of the quotient cosine polynomial |
| [`SignUncertainty.Discrete.UniformMinus.CosinePoly`](SignUncertainty/Discrete/UniformMinus/CosinePoly.lean) | The quotient cosine polynomial `L` and its sampled values |
| [`SignUncertainty.Discrete.UniformMinus.Fourier`](SignUncertainty/Discrete/UniformMinus/Fourier.lean) | The Fourier transform of the seed |
| [`SignUncertainty.Discrete.UniformMinus.Main`](SignUncertainty/Discrete/UniformMinus/Main.lean) | `A₋^disc(q) = ⌈√(2q+1)⌉` for every `q ≥ 3` |
| [`SignUncertainty.Discrete.UniformMinus.Params`](SignUncertainty/Discrete/UniformMinus/Params.lean) | Uniform minus construction: parameters and residue arithmetic |
| [`SignUncertainty.Discrete.UniformMinus.Seed`](SignUncertainty/Discrete/UniformMinus/Seed.lean) | The seed `b` of the uniform construction and its spatial properties |
| [`SignUncertainty.LowerBound.Compactness`](SignUncertainty/LowerBound/Compactness.lean) | Compactness and the nonzero limit: `A_s(1) ≤ liminf A_s^disc(q)/√(2q+1)` |
| [`SignUncertainty.LowerBound.Staircase`](SignUncertainty/LowerBound/Staircase.lean) | The staircase interpolation and its exact identities |
| [`SignUncertainty.LowerBound.WeakFourier`](SignUncertainty/LowerBound/WeakFourier.lean) | Fourier compatibility of the staircase in the weak sense |
| [`SignUncertainty.LowerBound.WeakLimit`](SignUncertainty/LowerBound/WeakLimit.lean) | Weak sequential compactness in `L²(ℝ)` |
| [`SignUncertainty.Main`](SignUncertainty/Main.lean) | The limiting assertion of Conjecture 3.4 |
| [`SignUncertainty.NegativeSign.MinusLower`](SignUncertainty/NegativeSign/MinusLower.lean) | The smoothed Poisson argument: `r(f) r(-f̂) < 1` forces compact support |
| [`SignUncertainty.NegativeSign.MinusPrepared`](SignUncertainty/NegativeSign/MinusPrepared.lean) | Prepared functions for the negative sign |
| [`SignUncertainty.NegativeSign.MinusValue`](SignUncertainty/NegativeSign/MinusValue.lean) | The value `A₋(1) = 1` |
| [`SignUncertainty.NegativeSign.Triangle`](SignUncertainty/NegativeSign/Triangle.lean) | The triangle and its Fourier transform |
| [`SignUncertainty.NegativeSign.Uniqueness`](SignUncertainty/NegativeSign/Uniqueness.lean) | A function and its Fourier transform cannot both vanish near infinity |
| [`SignUncertainty.PositiveSign.Hermite`](SignUncertainty/PositiveSign/Hermite.lean) | An explicit upper bound `A₊(1) ≤ 0.595` |
| [`SignUncertainty.PositiveSign.Minimizer`](SignUncertainty/PositiveSign/Minimizer.lean) | Existence of a minimizer for `A₊(1)` |
| [`SignUncertainty.PositiveSign.Regularity`](SignUncertainty/PositiveSign/Regularity.lean) | The strict-origin Schwartz approximation |
| [`SignUncertainty.PositiveSign.StepOne.Bathtub`](SignUncertainty/PositiveSign/StepOne/Bathtub.lean) | Bathtub inequalities |
| [`SignUncertainty.PositiveSign.StepOne.Moment`](SignUncertainty/PositiveSign/StepOne/Moment.lean) | The second-moment lemma |
| [`SignUncertainty.PositiveSign.StepOne.Origin`](SignUncertainty/PositiveSign/StepOne/Origin.lean) | Negativity near the origin |
| [`SignUncertainty.PositiveSign.StepOne.Window`](SignUncertainty/PositiveSign/StepOne/Window.lean) | A numerical bound for the window integral |
| [`SignUncertainty.PositiveSign.StrictOrigin`](SignUncertainty/PositiveSign/StrictOrigin.lean) | From negativity near the origin to Schwartz strict-origin functions |
| [`SignUncertainty.UpperBound.Prepared`](SignUncertainty/UpperBound/Prepared.lean) | Prepared functions |
| [`SignUncertainty.UpperBound.Upper`](SignUncertainty/UpperBound/Upper.lean) | The upper bound `limsup A_s^disc(q)/√(2q+1) ≤ A_s(1)`, for both signs |

</details>

## Building

[elan](https://github.com/leanprover/elan) installs the pinned toolchain (Lean `v4.36.0`). From the root of this repository, run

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

[Comparator](https://github.com/leanprover/comparator), part of Lake since Lean `v4.35.0` as `lake comparator`, checks a theorem without trusting the files that prove it. It checks that the formalization proves exactly the statement recorded in a challenge file, that the proof uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`, and that the Lean kernel accepts the proof term. A challenge file imports only Mathlib and restates the definitions its statement uses, copied from the formalization. Comparator checks that the formalization's definitions are identical, so each statement can be read in one file.

Each challenge `Challenge/<name>.lean` has its configuration `comparator/<name>.json`. `lean_lib Challenge` is not a default target, since its theorems are all `sorry`. From the root of this repository, run one challenge at a time:

```bash
lake comparator --config comparator/SignUncertaintyLimit.json
```

It exits with status 0 when it accepts the solution. It builds the project in a [bubblewrap](https://github.com/containers/bubblewrap) sandbox, so it needs `bwrap`, which runs on Linux. Without it, as on macOS, add `--inadvisably-no-sandbox` to run the builds without a sandbox; that suffices for checking proofs you trust.

## About this repository

The formalization is developed in the author's research repository, together with the paper, and
exported here by a script. Changes are made there.
