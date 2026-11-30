import OptimalFunctions.SignUncertainty.Discrete.Certificate
import OptimalFunctions.SignUncertainty.Discrete.Tent
import OptimalFunctions.SignUncertainty.Discrete.UniformMinus.Fourier
/-!
# `A₋^disc(q) = ⌈√(2q+1)⌉` for every `q ≥ 3`

Theorems 1.2 and 1.3 of the manuscript, proved at the end of §4.
With `N = 2q + 1` and `κ = ⌈√N⌉ - 1`, the seed `b` of `UniformMinus.Seed` gives the certificate
`a = b + D_N b` (`not_feasible_of_seed`), so `(κ, q)` is not `-1`-feasible; the tent witness
(`discConst_neg_le_ceil`) gives the matching upper bound. The same certificate gives the
summation formula of the manuscript (`exists_summation_formula`).

The construction covers `q = 3, 4` (`N = 7, 9`, `κ = 2`, `g = 1`), so the theorem holds for all
`q ≥ 3`, as in the manuscript. For `q = 1, 2` one has `κ = 1` and the lower bound
`A₋^disc(q) ≥ 2` is not covered by this argument.
-/

open Real

namespace Research.SignUncertainty

open UniformMinus

/-- **The uniform lower bound for given data**: `(g κ₀, q)` is not `-1`-feasible. -/
theorem not_feasible_of_params {q g N₀ κ₀ : ℕ} {t : ℤ} (hp : Params q g N₀ κ₀ t) :
    ¬ FeasibleVec (-1) q (g * κ₀) :=
  not_feasible_of_seed _ seed_neg (fun n _ => seed_nonneg hp n) (fun n _ => dft_seed_nonneg hp n)
    (fun _ => seed_eq_zero hp) (fun _ => dft_seed_eq_zero hp) (seed_endpoint_pos hp)

/-- Theorem 1.3 for even vectors on `ℤ`, with the cosine form `dft`: the form the proofs use. -/
theorem exists_summation_formula_vec {q : ℕ} (hq : 3 ≤ q) :
    ∃ a : ℕ → ℝ, (∀ m ∈ Finset.Icc (⌈√(2 * q + 1 : ℝ)⌉₊ - 1) q, 0 ≤ a m) ∧ 0 < a q ∧
      ∀ f : ℤ → ℝ, (∀ n, f (-n) = f n) →
        f 0 + 2 * ∑ m ∈ Finset.Icc (⌈√(2 * q + 1 : ℝ)⌉₊ - 1) q, a m * f m =
          dft q f 0 + 2 * ∑ m ∈ Finset.Icc (⌈√(2 * q + 1 : ℝ)⌉₊ - 1) q, a m * dft q f m :=
  let ⟨_, _, _, _, hp, hκ⟩ := exists_params hq
  hκ ▸ exists_summation_formula_of_seed (by linarith [hp.two_le]) _ seed_neg
    (fun n _ => seed_nonneg hp n) (fun n _ => dft_seed_nonneg hp n) (fun _ => seed_eq_zero hp)
    (fun _ => dft_seed_eq_zero hp) (seed_endpoint_pos hp)

set_option doc.verso true in
/-- *Theorem 1.3.* Let $`q \ge 3` and $`\kappa_q = \lceil\sqrt{2q+1}\rceil - 1`. There are
$`a(\kappa_q), \ldots, a(q) \ge 0` with $`a(q) > 0` such that
$$`f(0) + 2\sum_{m=\kappa_q}^{q} a(m)f(m) = \hat f(0) + 2\sum_{m=\kappa_q}^{q} a(m)\hat f(m)`
for every even $`f : \mathbb Z/(2q+1)\mathbb Z \to \mathbb R`. Since $`f` is real and even,
$`\hat f` is real, and Lean writes its real part. -/
@[blueprint "thm:summation-neg-one-general" (autoDeps := true)]
theorem exists_summation_formula {q : ℕ} (hq : 3 ≤ q) :
    ∃ a : ℕ → ℝ, (∀ m ∈ Finset.Icc (⌈√(2 * q + 1 : ℝ)⌉₊ - 1) q, 0 ≤ a m) ∧ 0 < a q ∧
      ∀ f : ZMod (2 * q + 1) → ℝ, (∀ n, f (-n) = f n) →
        f 0 + 2 * ∑ m ∈ Finset.Icc (⌈√(2 * q + 1 : ℝ)⌉₊ - 1) q, a m * f m =
          (udft q (fun n => (f n : ℂ)) 0).re + 2 * ∑ m ∈ Finset.Icc (⌈√(2 * q + 1 : ℝ)⌉₊ - 1) q,
            a m * (udft q (fun n => (f n : ℂ)) m).re := by
  obtain ⟨a, ha, hpos, hsum⟩ := exists_summation_formula_vec hq
  refine ⟨a, ha, hpos, fun f hf => ?_⟩
  simpa [← udft_re_eq_dft hf] using hsum (fun n => f n) fun n => by simp [hf]

set_option doc.verso true in
/-- The lower bound in the proof of Theorem 1.2: for $`q \ge 3`, no
$`f \in \mathscr A_-^{\mathrm{disc}}(q)` has $`k_-(f) \le \lceil\sqrt{2q+1}\rceil - 1`. -/
@[blueprint "thm:negdiscexact.lower" (autoDeps := true)]
theorem not_feasible_ceil_sub_one {q : ℕ} (hq : 3 ≤ q) :
    ¬ FeasibleVec (-1) q (⌈√(2 * q + 1 : ℝ)⌉₊ - 1) :=
  let ⟨a, ha, hpos, hsum⟩ := exists_summation_formula_vec hq
  not_feasible_of_summation_formula a ha hpos hsum

set_option doc.verso true in
/-- *Theorem 1.2.* For all $`q \ge 3`,
$`\mathrm A_-^{\mathrm{disc}}(q) = \lceil\sqrt{2q+1}\rceil`. -/
@[blueprint "thm:negdiscexact" (autoDeps := true)]
theorem discConst_neg_eq_ceil {q : ℕ} (hq : 3 ≤ q) : discConst (-1) q = ⌈√(2 * q + 1 : ℝ)⌉₊ :=
  le_antisymm (discConst_neg_le_ceil hq) (le_discConst (feasible_tent hq) fun _ hk =>
    not_lt.1 fun hlt => not_feasible_ceil_sub_one hq (hk.mono (by lia)))

end Research.SignUncertainty
