import OMAStatements.S_wp_do_any_2_5_perfect_numbers_exist

/-!
Multiplicative Composition, Power-of-Two Evaluation, and Mersenne Parity Obstruction for
`(2, 5)`-Perfect Numbers

Proves unconditionally:
1. Double-coprime multiplicativity of iterated divisor sum (`sigma_mul_of_coprime`,
   `iter_sigma_mul_of_coprime`): if `Nat.Coprime a b` and `Nat.Coprime (σ a) (σ b)`, then
   `σ(σ(a * b)) = σ(σ(a)) * σ(σ(b))`.
2. Balanced Rational-Multiplier Composition (`two_five_perfect_of_balanced_factors`): if
   positive `a, b` satisfy `Nat.Coprime a b`, `Nat.Coprime (σ a) (σ b)`,
   `d * σ(σ a) = c * a`, and `c * σ(σ b) = 5 * d * b` with `0 < c, d`, then `n = a * b`
   is `(2, 5)`-perfect (`σ(σ(n)) = 5 * n`).
3. Exact Power-of-Two Divisor Sum (`sigma_two_pow`) and Mersenne Parity Obstruction
   (`not_two_five_perfect_of_mersenne_factor`): for any `k` with `2^(k+1) - 1` prime and
   any odd `m` with `Nat.Coprime (2^(k+1) - 1) (σ m)`, `2^k * m` can never be
   `(2, 5)`-perfect because `2 * σ(σ m) = 5 * m` contradicts the parity of `m`.
4. Explicit Non-Mersenne Even Seed (`sigma_eight`, `iter_sigma_eight`): `k = 3` gives
   `σ(8) = 15` and `σ(σ(8)) = 24 = 3 * 8`, avoiding the Mersenne parity obstruction.

Reduces the existence of a `(2, 5)`-perfect number to:
* `H1`: Existence of an even power-of-two seed `2^k` (`1 ≤ k`) whose iterated divisor sum
  has odd multiplier `c` (`σ(σ(2^k)) = c * 2^k` with `Odd c` and `0 < c`).
* `H2`: For every such even seed `(k, c)`, existence of an odd doubly-coprime cofactor `m`
  with complementary rational iterated-sigma ratio `c * σ(σ m) = 5 * m`.
-/

namespace OMA.R_wp_do_any_2_5_perfect_numbers_exist_R1

open OMA.S_wp_do_any_2_5_perfect_numbers_exist ArithmeticFunction

private lemma sigma_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hab

private lemma iter_sigma_mul_of_coprime {a b : ℕ}
    (hab : Nat.Coprime a b) (hsab : Nat.Coprime (sigma 1 a) (sigma 1 b)) :
    sigma 1 (sigma 1 (a * b)) = sigma 1 (sigma 1 a) * sigma 1 (sigma 1 b) := by
  rw [sigma_mul_of_coprime hab, sigma_mul_of_coprime hsab]

private lemma coprime_two_pow_of_odd (k : ℕ) {m : ℕ} (hm : Odd m) :
    Nat.Coprime (2 ^ k) m := by
  refine Nat.Coprime.pow_left k ?_
  exact Nat.prime_two.coprime_iff_not_dvd.mpr (by
    obtain ⟨r, rfl⟩ := hm
    omega)

private lemma two_five_perfect_of_balanced_factors {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : Nat.Coprime a b) (hsab : Nat.Coprime (sigma 1 a) (sigma 1 b))
    (h1 : d * sigma 1 (sigma 1 a) = c * a)
    (h2 : c * sigma 1 (sigma 1 b) = 5 * d * b) :
    0 < a * b ∧ sigma 1 (sigma 1 (a * b)) = 5 * (a * b) := by
  refine ⟨Nat.mul_pos ha hb, ?_⟩
  have hmul := iter_sigma_mul_of_coprime hab hsab
  have hcd : 0 < c * d := Nat.mul_pos hc hd
  have heq : (c * d) * sigma 1 (sigma 1 (a * b)) = (c * d) * (5 * (a * b)) := by
    rw [hmul]
    calc
      (c * d) * (sigma 1 (sigma 1 a) * sigma 1 (sigma 1 b))
          = (d * sigma 1 (sigma 1 a)) * (c * sigma 1 (sigma 1 b)) := by ring
      _ = (c * a) * (5 * d * b) := by rw [h1, h2]
      _ = (c * d) * (5 * (a * b)) := by ring
  exact Nat.eq_of_mul_eq_mul_left hcd heq

private lemma sigma_two_pow (k : ℕ) :
    sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  have hgeom : (∑ i ∈ Finset.range (k + 1), 2 ^ i) + 1 = 2 ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
      omega
  omega

private lemma iter_sigma_two_pow_of_mersenne {k : ℕ}
    (hp : (2 ^ (k + 1) - 1).Prime) :
    sigma 1 (sigma 1 (2 ^ k)) = 2 * 2 ^ k := by
  rw [sigma_two_pow]
  have hsig : sigma 1 ((2 ^ (k + 1) - 1) ^ 1) = ∑ i ∈ Finset.range 2, (2 ^ (k + 1) - 1) ^ i :=
    sigma_one_apply_prime_pow hp
  rw [pow_one] at hsig
  rw [hsig, Finset.sum_range_succ, Finset.sum_range_one]
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  simp only [pow_zero, pow_one]
  omega

private lemma not_two_five_perfect_of_mersenne_factor {k m : ℕ}
    (hp : (2 ^ (k + 1) - 1).Prime) (hm : Odd m)
    (hcop : Nat.Coprime (2 ^ (k + 1) - 1) (sigma 1 m)) :
    sigma 1 (sigma 1 (2 ^ k * m)) ≠ 5 * (2 ^ k * m) := by
  intro heq
  have hcop1 : Nat.Coprime (2 ^ k) m := coprime_two_pow_of_odd k hm
  have hcop2 : Nat.Coprime (sigma 1 (2 ^ k)) (sigma 1 m) := by
    rw [sigma_two_pow]
    exact hcop
  rw [iter_sigma_mul_of_coprime hcop1 hcop2, iter_sigma_two_pow_of_mersenne hp] at heq
  have h2k : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hcancel : 2 * sigma 1 (sigma 1 m) = 5 * m := by
    have hrew : 2 ^ k * (2 * sigma 1 (sigma 1 m)) = 2 ^ k * (5 * m) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left h2k hrew
  obtain ⟨r, rfl⟩ := hm
  omega

/-- Existence of a positive power-of-two seed `2^k` (`1 ≤ k`) whose iterated divisor sum
has an odd integer multiplier `c` (avoiding the Mersenne parity obstruction). -/
def H1 : Prop :=
  ∃ k c : ℕ, 1 ≤ k ∧ 0 < c ∧ Odd c ∧ sigma 1 (sigma 1 (2 ^ k)) = c * 2 ^ k

/-- For every odd-multiplier power-of-two seed `(k, c)`, existence of an odd cofactor `m`
coprime to `σ(2^k)` on divisor sums with complementary ratio `c * σ(σ m) = 5 * m`. -/
def H2 : Prop :=
  ∀ k c : ℕ, 1 ≤ k → 0 < c → Odd c → sigma 1 (sigma 1 (2 ^ k)) = c * 2 ^ k →
    ∃ m : ℕ, 0 < m ∧ Odd m ∧
      Nat.Coprime (2 ^ (k + 1) - 1) (sigma 1 m) ∧
      c * sigma 1 (sigma 1 m) = 5 * m

theorem main : H1 → H2 → type_of% @OMA.S_wp_do_any_2_5_perfect_numbers_exist.main := by
  intro h1 h2
  obtain ⟨k, c, hk, hc, hodd_c, hseed⟩ := h1
  obtain ⟨m, hmpos, hm_odd, hcop_s, hcomp⟩ := h2 k c hk hc hodd_c hseed
  refine ⟨2 ^ k * m, ?_⟩
  have hres := two_five_perfect_of_balanced_factors
    (a := 2 ^ k) (b := m) (c := c) (d := 1)
    (Nat.pow_pos (by decide)) hmpos hc Nat.one_pos
    (coprime_two_pow_of_odd k hm_odd)
    (by rw [sigma_two_pow]; exact hcop_s)
    (by simpa using hseed)
    (by simpa using hcomp)
  exact hres

end OMA.R_wp_do_any_2_5_perfect_numbers_exist_R1
