import OptimalFunctions.SignUncertainty.Defs
/-!
# Uniform minus construction: parameters and residue arithmetic

The notation of §4 of the manuscript, (4.1) and (4.2). With
`N = 2q + 1` and the excluded cutoff `κ = ⌈√N⌉ - 1`, put `g = gcd(N, κ)`, `N₀ = N/g`,
`κ₀ = κ/g`, and let `t` be the negative inverse of `κ₀` modulo `N₀`, so `t κ₀ ≡ -1 (mod N₀)`.

* `QuotParams N₀ κ₀ t`: the hypotheses on the quotient cycle used by the cosine polynomial `L`
  and its coefficients: `t κ₀ ≡ -1 (mod N₀)`, `κ₀ ≥ 1` and `2κ₀ < N₀`.
* `Params q g N₀ κ₀ t`: the full data, `N = g N₀`, `t κ₀ ≡ -1 (mod N₀)`, `κ² < N` and `κ ≥ 2`
  for `κ = g κ₀`. The construction never uses `g = gcd(N, κ)` itself, only these facts. The
  case `g = 1` is the coprime case of Remark 4.6 of the manuscript.
* The residue facts behind the vanishing of `b̂` in the proof of Proposition 4.5: for
  `2 ≤ |n| < κ` no mode `|m| ≤ κ₀` satisfies `m ≡ κ₀ n (mod N₀)`, and for `n = 1` only
  `m = κ₀` does.
* `exists_params`: for `q ≥ 3` such data exist with `g κ₀ = ⌈√(2q+1)⌉ - 1`.

As in the manuscript, every step only needs `κ ≥ 2` and `κ² < N`, which hold for `q ≥ 3`
(`q = 3, 4` give `N = 7, 9`, `κ = 2`, `g = 1`).
-/

open Real

namespace Research.SignUncertainty.UniformMinus

/-- Hypotheses on the quotient cycle `ℤ/N₀`: `t κ₀ ≡ -1 (mod N₀)`, `κ₀ ≥ 1` and `2κ₀ < N₀`. -/
structure QuotParams (N₀ κ₀ : ℕ) (t : ℤ) : Prop where
  /-- `t` is the negative inverse of `κ₀` modulo `N₀`. -/
  inv : (N₀ : ℤ) ∣ t * κ₀ + 1
  /-- `κ₀ ≥ 1`. -/
  one_le : 1 ≤ κ₀
  /-- `2κ₀ < N₀`, so the signed modes `|m| ≤ κ₀` are distinct modulo `N₀`. -/
  two_mul_lt : 2 * κ₀ < N₀

set_option doc.verso true in
/-- *(4.2)* and the data around it. With $`N = 2q + 1` and $`\kappa = g\kappa_0`: $`N = gN_0`,
$`t\kappa_0 \equiv -1 \pmod{N_0}`, $`\kappa^2 < N` and $`\kappa \ge 2`. The formalization uses
only these facts, not $`g = \gcd(N, \kappa)`. -/
@[blueprint "eqn:t-mod-inv" (autoDeps := true)]
structure Params (q g N₀ κ₀ : ℕ) (t : ℤ) : Prop where
  /-- $`N = gN_0`. -/
  card_eq : 2 * q + 1 = g * N₀
  /-- $`t` is the negative inverse of $`\kappa_0` modulo $`N_0`. -/
  inv : (N₀ : ℤ) ∣ t * κ₀ + 1
  /-- $`\kappa^2 < N` ("Why the square root appears"). -/
  sq_lt : (g * κ₀) ^ 2 < 2 * q + 1
  /-- $`\kappa \ge 2`. -/
  two_le : 2 ≤ g * κ₀

/-- The offset `r = (g - 1)/2` of the translated residue class. -/
def offset (g : ℕ) : ℕ := (g - 1) / 2

namespace QuotParams

variable {N₀ κ₀ : ℕ} {t : ℤ}

lemma isCoprime (hp : QuotParams N₀ κ₀ t) : IsCoprime t N₀ :=
  hp.inv.elim fun c hc => ⟨-κ₀, c, by linear_combination -hc⟩

/-- `t` is a unit modulo `N₀`. -/
lemma dvd_of_dvd_mul (hp : QuotParams N₀ κ₀ t) {k : ℤ} (h : (N₀ : ℤ) ∣ t * k) :
    (N₀ : ℤ) ∣ k :=
  hp.isCoprime.symm.dvd_of_dvd_mul_left h

/-- `m t + n ≡ 0 ⟺ m ≡ κ₀ n (mod N₀)`: the mode `e^{imθ}` lands at the frequencies `n` with
`κ₀ n ≡ m`, as in the proof of Proposition 4.5 of the manuscript. -/
lemma dvd_mul_add_iff (hp : QuotParams N₀ κ₀ t) (m n : ℤ) :
    (N₀ : ℤ) ∣ m * t + n ↔ (N₀ : ℤ) ∣ m - κ₀ * n := by
  constructor <;> intro h
  · convert h.linear_comb hp.inv (-κ₀) m using 1; ring
  · convert h.linear_comb hp.inv t n using 1; ring

/-- For `n = 1` the only signed mode `|m| ≤ κ₀` with `m ≡ κ₀ (mod N₀)` is `m = κ₀`. -/
lemma eq_of_dvd_sub (hp : QuotParams N₀ κ₀ t) {m : ℤ} (hm : |m| ≤ κ₀)
    (h : (N₀ : ℤ) ∣ m - κ₀) : m = κ₀ :=
  sub_eq_zero.1 <| Int.eq_zero_of_abs_lt_dvd h <| by have := hp.two_mul_lt; grind [abs_le, abs_lt]

end QuotParams

namespace Params

variable {q g N₀ κ₀ : ℕ} {t : ℤ}

lemma odd_g (hp : Params q g N₀ κ₀ t) : Odd g :=
  (Nat.odd_mul.1 (hp.card_eq ▸ odd_two_mul_add_one q)).1

lemma odd_N₀ (hp : Params q g N₀ κ₀ t) : Odd N₀ :=
  (Nat.odd_mul.1 (hp.card_eq ▸ odd_two_mul_add_one q)).2

/-- `κ κ₀ < N₀`, the quotient form of `κ² < N`. -/
lemma mul_lt (hp : Params q g N₀ κ₀ t) : g * κ₀ * κ₀ < N₀ :=
  Nat.lt_of_mul_lt_mul_left (a := g) <| by linarith [hp.sq_lt, hp.card_eq]

lemma quot (hp : Params q g N₀ κ₀ t) : QuotParams N₀ κ₀ t :=
  ⟨hp.inv, Nat.pos_of_mul_pos_left (two_pos.trans_le hp.two_le),
    (Nat.mul_le_mul_right κ₀ hp.two_le).trans_lt hp.mul_lt⟩

/-- The endpoint lies on the translated class: `q = r + g (N₀ - 1)/2` with `r = (g - 1)/2`
(§4 of the manuscript). -/
lemma q_eq (hp : Params q g N₀ κ₀ t) : q = offset g + g * ((N₀ - 1) / 2) := by
  obtain ⟨a, rfl⟩ := hp.odd_g
  obtain ⟨b, rfl⟩ := hp.odd_N₀
  grind [offset, hp.card_eq]

set_option doc.verso true in
/-- In the proof of Proposition 4.5: for $`2 \le |n| < \kappa` and $`|m| \le \kappa_0`,
$`m \not\equiv \kappa_0 n \pmod{N_0}`, because $`\kappa_0 < \kappa_0|n| < N_0 - \kappa_0`. So the
sum (4.9) is empty. -/
@[blueprint "prop:a-general-valid.mode-gap" (autoDeps := true)]
lemma not_dvd_sub (hp : Params q g N₀ κ₀ t) {n m : ℤ} (hn : 2 ≤ |n|) (hn' : |n| < (g * κ₀ : ℕ))
    (hm : |m| ≤ κ₀) : ¬ (N₀ : ℤ) ∣ m - κ₀ * n := by
  intro h
  have hk : (1 : ℤ) ≤ κ₀ := mod_cast hp.quot.one_le
  have hlt : (g * κ₀ * κ₀ : ℤ) < N₀ := mod_cast hp.mul_lt
  push_cast at hn'
  have h1 : |m - κ₀ * n| ≤ |m| + κ₀ * |n| := by simpa [abs_mul] using abs_sub m (κ₀ * n)
  rw [sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h (by nlinarith)), abs_mul, Nat.abs_cast] at hm
  nlinarith

end Params

/-- `(⌈√N⌉ - 1)² < N`: the excluded cutoff satisfies `κ² < N`. -/
lemma sq_ceil_sqrt_sub_one_lt {N : ℕ} (hN : 0 < N) : (⌈√(N : ℝ)⌉₊ - 1) ^ 2 < N := by
  have h : ((⌈√(N : ℝ)⌉₊ - 1 : ℕ) : ℝ) < √N := Nat.lt_ceil.1 (Nat.sub_one_lt (by positivity))
  exact_mod_cast (Real.lt_sqrt (Nat.cast_nonneg _)).1 h

/-- For `q ≥ 3`, `⌈√(2q+1)⌉ - 1 ≥ 2`. -/
lemma two_le_ceil_sqrt_sub_one {q : ℕ} (hq : 3 ≤ q) : 2 ≤ ⌈√(2 * q + 1 : ℝ)⌉₊ - 1 := by
  have hq' : (3 : ℝ) ≤ q := mod_cast hq
  exact Nat.le_sub_one_of_lt <| Nat.lt_ceil.2 <| Real.lt_sqrt_of_sq_lt <| by norm_num; linarith

set_option doc.verso true in
/-- For $`q \ge 3` the data exist with $`g\kappa_0 = \lceil\sqrt{2q+1}\rceil - 1`: take
$`g = \gcd(N, \kappa)` and $`t` from Bézout on the coprime quotient pair. -/
@[blueprint "eqn:t-mod-inv.exists" (autoDeps := true)]
theorem exists_params {q : ℕ} (hq : 3 ≤ q) :
    ∃ g N₀ κ₀ t, Params q g N₀ κ₀ t ∧ g * κ₀ = ⌈√(2 * q + 1 : ℝ)⌉₊ - 1 := by
  obtain ⟨N₀, κ₀, hcop, hN, hκ⟩ := Nat.exists_coprime (2 * q + 1) (⌈√(2 * q + 1 : ℝ)⌉₊ - 1)
  obtain ⟨u, v, huv⟩ := hcop.isCoprime
  have hgκ := (mul_comm _ _).trans hκ.symm
  refine ⟨_, N₀, κ₀, -v, ⟨hN.trans (mul_comm _ _), ⟨u, by linear_combination -huv⟩, ?_, ?_⟩, hgκ⟩
  · rw [hgκ]; simpa using sq_ceil_sqrt_sub_one_lt (N := 2 * q + 1) (by lia)
  · rw [hgκ]; exact two_le_ceil_sqrt_sub_one hq

end Research.SignUncertainty.UniformMinus
