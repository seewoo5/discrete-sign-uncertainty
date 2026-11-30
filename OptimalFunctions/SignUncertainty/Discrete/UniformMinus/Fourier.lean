import OptimalFunctions.SignUncertainty.Discrete.UniformMinus.Coefficients
import OptimalFunctions.SignUncertainty.Discrete.UniformMinus.Seed
/-!
# The Fourier transform of the seed

The second half of the proof of Proposition 4.5 of the manuscript, with the formula (4.9).
With `δ = π/N₀`, `φ_n = 2πrn/N`,
`A = cos δ` and `B = cos(π/N)`, the quotient weights have the exponential coefficients
`U_m = 2μ_m + B(μ_{m-1} + μ_{m+1})` and `R_m = Aμ_m - (e^{iδ}μ_{m-1} + e^{-iδ}μ_{m+1})/2`,
and (`dft_seed`)
`(√N/N₀) b̂(n) = ∑_{|m| ≤ κ₀, m ≡ κ₀n (N₀)} [(2 + 2A cos φ_n) μ_m
  + (B - cos(φ_n - δ)) μ_{m-1} + (B - cos(φ_n + δ)) μ_{m+1}]`.

The reflected class has the same cosine transform as the translated one (`dft_comp_neg`), which
gives the factor `2 Re(e^{-iφ_n} R_m)`.

* `dft_seed_nonneg`: every multiplier is nonnegative (`φ_n ± δ = π(2rn ± g)/N` is an odd
  multiple of `π/N`) and `μ ≥ 0`.
* `dft_seed_eq_zero`: `b̂(n) = 0` for `1 ≤ |n| < κ`. For `2 ≤ |n| < κ` no mode lands at `n`
  (`Params.not_dvd_sub`). At `n = 1` only the outer mode `m = κ₀` lands, with coefficient
  `(B - cos(φ_1 - δ)) μ_{κ₀-1} = 0` since `2r - g = -1`; `n = -1` follows by evenness.
-/

open Real Finset

namespace Research.SignUncertainty.UniformMinus

/-- The phase `φ_n = 2πrn/N` of the translated class, `r = (g-1)/2`. -/
noncomputable def phase (q g : ℕ) (n : ℤ) : ℝ :=
  2 * π * offset g * n / (2 * q + 1)

/-- The coefficient of mode `m` in `(√N/N₀) b̂(n)`:
`(2 + 2A cos φ_n) μ_m + (B - cos(φ_n - δ)) μ_{m-1} + (B - cos(φ_n + δ)) μ_{m+1}`. -/
noncomputable def fourierCoeff (q g N₀ κ₀ : ℕ) (t : ℤ) (n m : ℤ) : ℝ :=
  (2 + 2 * cos (π / N₀) * cos (phase q g n)) * mu N₀ κ₀ t m +
    (cos (π / (2 * q + 1)) - cos (phase q g n - π / N₀)) * mu N₀ κ₀ t (m - 1) +
    (cos (π / (2 * q + 1)) - cos (phase q g n + π / N₀)) * mu N₀ κ₀ t (m + 1)

variable {q g N₀ κ₀ : ℕ} {t : ℤ}

/-! ### Exponential coefficients of the quotient weights -/

/-- Shifting the summation index by one on `[-K, K]` when the two boundary terms vanish:
`∑_{(-K, K+1]} F + F(-K) = ∑_{[-K, K+1]} F = ∑_{[-K, K+1)} F + F(K+1)`. -/
private lemma sum_Icc_shift (K : ℕ) (F : ℤ → ℂ) (h1 : F (-K) = 0) (h2 : F (K + 1) = 0) :
    ∑ m ∈ Icc (-(K : ℤ)) K, F (m + 1) = ∑ m ∈ Icc (-(K : ℤ)) K, F m := by
  have h := (sum_Ioc_add_eq_sum_Icc (f := F) (by lia : -(K : ℤ) ≤ K + 1)).trans
    (sum_Ico_add_eq_sum_Icc (by lia)).symm
  rwa [h1, h2, add_zero, add_zero, ← Icc_add_one_left_eq_Ioc, Ico_add_one_right_eq_Icc,
    ← map_add_right_Icc, sum_map] at h

/-- Multiplying `∑ μ_m e^{imθ}` by `a + b e^{iθ} + c e^{-iθ}` shifts the coefficients. -/
private lemma sum_mu_mul (θ : ℝ) (a b c : ℂ) :
    (∑ m ∈ Icc (-(κ₀ : ℤ)) κ₀, (mu N₀ κ₀ t m : ℂ) * Complex.exp (m * θ * Complex.I)) *
        (a + b * Complex.exp (θ * Complex.I) + c * Complex.exp (-θ * Complex.I)) =
      ∑ m ∈ Icc (-(κ₀ : ℤ)) κ₀, (a * mu N₀ κ₀ t m + b * mu N₀ κ₀ t (m - 1) +
        c * mu N₀ κ₀ t (m + 1)) * Complex.exp (m * θ * Complex.I) := by
  have hb := sum_Icc_shift κ₀ (fun m => b * mu N₀ κ₀ t (m - 1) * Complex.exp (m * θ * Complex.I))
    (by rw [mu_eq_zero (by grind)]; simp) (by rw [mu_eq_zero (by grind)]; simp)
  have hc := sum_Icc_shift κ₀ (fun m => c * mu N₀ κ₀ t m * Complex.exp (↑(m - 1) * θ * Complex.I))
    (by rw [mu_eq_zero (by grind)]; simp) (by rw [mu_eq_zero (by grind)]; simp)
  simp only [add_sub_cancel_right] at hb hc
  simp only [sum_mul, add_mul, sum_add_distrib, ← hb, hc]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun m _ => by push_cast [sub_eq_add_neg, add_mul, Complex.exp_add]; ring_nf

/-- `U(θ) = ∑_{|m| ≤ κ₀} (2μ_m + B(μ_{m-1} + μ_{m+1})) e^{imθ}`. -/
lemma centralWeight_eq_sum (hp : QuotParams N₀ κ₀ t) (θ : ℝ) :
    (centralWeight q N₀ κ₀ t θ : ℂ) = ∑ m ∈ Icc (-(κ₀ : ℤ)) κ₀,
      ((2 * mu N₀ κ₀ t m + cos (π / (2 * q + 1)) * (mu N₀ κ₀ t (m - 1) + mu N₀ κ₀ t (m + 1)) :
        ℝ) : ℂ) * Complex.exp (m * θ * Complex.I) := by
  rw [centralWeight, Complex.ofReal_mul, cosPoly_cos_eq_sum hp]
  convert sum_mu_mul θ 2 (cos (π / (2 * q + 1)) : ℂ) (cos (π / (2 * q + 1)) : ℂ) using 2 <;>
    push_cast [Complex.cos] <;> ring

/-- `R(θ) = ∑_{|m| ≤ κ₀} (Aμ_m - (e^{iδ}μ_{m-1} + e^{-iδ}μ_{m+1})/2) e^{imθ}`. -/
lemma shiftWeight_eq_sum (hp : QuotParams N₀ κ₀ t) (θ : ℝ) :
    (shiftWeight N₀ κ₀ t θ : ℂ) = ∑ m ∈ Icc (-(κ₀ : ℤ)) κ₀,
      (((cos (π / N₀) * mu N₀ κ₀ t m : ℝ) : ℂ) -
        (Complex.exp ((π / N₀ : ℝ) * Complex.I) * mu N₀ κ₀ t (m - 1) +
          Complex.exp (-(π / N₀ : ℝ) * Complex.I) * mu N₀ κ₀ t (m + 1)) / 2) *
        Complex.exp (m * θ * Complex.I) := by
  rw [shiftWeight, Complex.ofReal_mul, cosPoly_cos_eq_sum hp]
  convert sum_mu_mul θ (cos (π / N₀) : ℂ) (-Complex.exp ((π / N₀ : ℝ) * Complex.I) / 2)
    (-Complex.exp (-(π / N₀ : ℝ) * Complex.I) / 2) using 2 <;>
    push_cast [Complex.cos, add_mul, neg_add, Complex.exp_add] <;> ring

/-! ### The transform -/

private lemma re_exp_mul (φ δ a b c : ℝ) :
    (Complex.exp (-(φ : ℂ) * Complex.I) * (((cos δ * a : ℝ) : ℂ) -
      (Complex.exp ((δ : ℂ) * Complex.I) * b + Complex.exp (-(δ : ℂ) * Complex.I) * c) / 2)).re =
      cos δ * cos φ * a - (cos (φ - δ) * b + cos (φ + δ) * c) / 2 := by
  simp only [← Complex.ofReal_neg, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg,
    cos_sub, cos_add]
  ring

/-- The DFT of the central class: `(√N/N₀) (central)^(n) = ∑_{m ≡ κ₀ n} U_m`. -/
lemma dft_central (hp : Params q g N₀ κ₀ t) (n : ℤ) :
    dft q (central q g N₀ κ₀ t) n = N₀ * mesh q * ∑ m ∈ Icc (-(κ₀ : ℤ)) κ₀,
      if (N₀ : ℤ) ∣ m - κ₀ * n then
        2 * mu N₀ κ₀ t m + cos (π / (2 * q + 1)) * (mu N₀ κ₀ t (m - 1) + mu N₀ κ₀ t (m + 1))
      else 0 := by
  simpa [dft_eq_re_cdft, central, hp.quot.dvd_mul_add_iff, Complex.re_sum, apply_ite Complex.re,
    -Complex.ofReal_add] using
    congrArg Complex.re (cdft_comb_trig hp.card_eq t 0 (centralWeight_eq_sum (q := q) hp.quot) n)

/-- The DFT of the translated class: `(√N/N₀) (shifted)^(n) = ∑_{m ≡ κ₀ n} Re(e^{-iφ_n} R_m)`. -/
lemma dft_shifted (hp : Params q g N₀ κ₀ t) (n : ℤ) :
    dft q (shifted q g N₀ κ₀ t) n = N₀ * mesh q * ∑ m ∈ Icc (-(κ₀ : ℤ)) κ₀,
      if (N₀ : ℤ) ∣ m - κ₀ * n then
        cos (π / N₀) * cos (phase q g n) * mu N₀ κ₀ t m -
          (cos (phase q g n - π / N₀) * mu N₀ κ₀ t (m - 1) +
            cos (phase q g n + π / N₀) * mu N₀ κ₀ t (m + 1)) / 2
      else 0 := by
  simp only [dft_eq_re_cdft, shifted, Complex.ofReal_mul]
  rw [cdft_comb_trig hp.card_eq t (offset g) (shiftWeight_eq_sum hp.quot), mul_assoc, mul_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [hp.quot.dvd_mul_add_iff, mul_ite, mul_zero, apply_ite Complex.re, Complex.zero_re,
    re_exp_mul, phase, Int.cast_natCast]

set_option doc.verso true in
/-- *(4.9)*, in the proof of Proposition 4.5: the Fourier transform of $`b`. With
$`\phi_n = 2\pi rn/N` and $`\delta = \pi/N_0`,
$$`\begin{aligned}
\hat b(n) = \frac{N_0}{\sqrt N} \sum_m \bigl[&(2 + 2A\cos\phi_n)\mu_m \\
&+ (B - \cos(\phi_n - \delta))\mu_{m-1} \\
&+ (B - \cos(\phi_n + \delta))\mu_{m+1}\bigr],
\end{aligned}`
where $`m` runs over $`|m| \le \kappa_0` with $`m \equiv \kappa_0 n \pmod{N_0}`. -/
@[blueprint "prop:a-general-valid.fourier" (autoDeps := true)]
lemma dft_seed (hp : Params q g N₀ κ₀ t) (n : ℤ) :
    dft q (seed q g N₀ κ₀ t) n = N₀ * mesh q * ∑ m ∈ Icc (-(κ₀ : ℤ)) κ₀,
      if (N₀ : ℤ) ∣ m - κ₀ * n then fourierCoeff q g N₀ κ₀ t n m else 0 := by
  unfold seed
  rw [dft_add, dft_add, dft_comp_neg, dft_central hp, dft_shifted hp, ← mul_add, ← mul_add,
    ← sum_add_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun m _ => by unfold fourierCoeff; split_ifs <;> ring)

/-- `φ_n + s δ = π(2rn + s g)/N`, since `δ = π/N₀ = πg/N`. -/
private lemma phase_add_mul (hp : Params q g N₀ κ₀ t) (n s : ℤ) :
    phase q g n + s * (π / N₀) =
      π * ((2 * offset g * n + s * g : ℤ) : ℝ) / ((2 * q + 1 : ℕ) : ℝ) := by
  rw [phase]
  push_cast [show (2 * q + 1 : ℝ) = g * N₀ by exact_mod_cast hp.card_eq]
  field_simp [Nat.cast_ne_zero.2 hp.odd_g.pos.ne', Nat.cast_ne_zero.2 hp.odd_N₀.pos.ne']

/-- With `H = 2` every multiplier is nonnegative: `2 + 2A cos φ_n ≥ 0`, and
`φ_n ± δ = π(2rn ± g)/N` is an odd multiple of `π/N`, so `B - cos(φ_n ± δ) ≥ 0`. -/
lemma fourierCoeff_nonneg (hp : Params q g N₀ κ₀ t) (n m : ℤ) :
    0 ≤ fourierCoeff q g N₀ κ₀ t n m := by
  have hB (s : ℤ) (hs : Odd s) : 0 ≤ cos (π / (2 * q + 1)) - cos (phase q g n + s * (π / N₀)) := by
    rw [sub_nonneg, phase_add_mul hp]
    exact_mod_cast cos_odd_le (M := 2 * q + 1) (by lia)
      (((even_two_mul (offset g : ℤ)).mul_right n).add_odd (hs.mul hp.odd_g.natCast))
  have h1 := hB (-1) odd_neg_one
  have h2 := hB 1 odd_one
  push_cast [neg_one_mul, ← sub_eq_add_neg, one_mul] at h1 h2
  have hA : 0 ≤ 2 + 2 * cos (π / N₀) * cos (phase q g n) := by
    nlinarith [neg_one_le_cos (π / N₀), cos_le_one (π / N₀), neg_one_le_cos (phase q g n),
      cos_le_one (phase q g n)]
  have hμ := mu_nonneg hp.quot
  exact add_nonneg (add_nonneg (mul_nonneg hA (hμ m)) (mul_nonneg h1 (hμ _))) (mul_nonneg h2 (hμ _))

set_option doc.verso true in
/-- In the proof of Proposition 4.5: at $`n = 1` the term of $`m = \kappa_0` in (4.9) is
$`(B - \cos(\phi_1 - \delta))\mu_{\kappa_0 - 1} = 0`, since
$`\phi_1 - \delta = \pi(2r - g)/N = -\pi/N`. -/
@[blueprint "prop:a-general-valid.cancellation" (autoDeps := true)]
lemma fourierCoeff_one_kappa (hp : Params q g N₀ κ₀ t) : fourierCoeff q g N₀ κ₀ t 1 κ₀ = 0 := by
  have h := phase_add_mul hp 1 (-1)
  rw [show 2 * (offset g : ℤ) * 1 + -1 * g = -1 by
    have := Nat.odd_iff.1 hp.odd_g; unfold offset; lia] at h
  push_cast at h
  rw [fourierCoeff, mu_eq_zero (m := κ₀) (by simp), mu_eq_zero (m := (κ₀ : ℤ) + 1) (by grind),
    show phase q g 1 - π / N₀ = -(π / (2 * q + 1)) by linear_combination h, cos_neg]
  ring

set_option doc.verso true in
/-- *Fourier signs*: $`\hat b(n) \ge 0` for every $`n`. -/
lemma dft_seed_nonneg (hp : Params q g N₀ κ₀ t) (n : ℤ) : 0 ≤ dft q (seed q g N₀ κ₀ t) n := by
  rw [dft_seed hp]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mesh_pos q).le)
    (sum_nonneg fun m _ => ite_nonneg (fourierCoeff_nonneg hp n m) le_rfl)

set_option doc.verso true in
/-- *Fourier zeros*: $`\hat b(n) = 0` for $`1 \le |n| < \kappa`. -/
lemma dft_seed_eq_zero (hp : Params q g N₀ κ₀ t) {n : ℤ} (hn : 1 ≤ |n|)
    (hn' : |n| < (g * κ₀ : ℕ)) : dft q (seed q g N₀ κ₀ t) n = 0 := by
  wlog h0 : 0 < n generalizing n
  · rw [← dft_neg, this (by rwa [abs_neg]) (by rwa [abs_neg]) (by grind)]
  rw [dft_seed hp, sum_eq_zero fun m hm => ?_, mul_zero]
  obtain rfl | h1 := (show 1 ≤ n by lia).eq_or_lt
  · exact ite_eq_right_iff.2 fun hd => (hp.quot.eq_of_dvd_sub (abs_le.2 (mem_Icc.1 hm))
      (by simpa using hd)) ▸ fourierCoeff_one_kappa hp
  · exact ite_eq_right (hp.not_dvd_sub (by grind) hn' (abs_le.2 (mem_Icc.1 hm)))

end Research.SignUncertainty.UniformMinus
