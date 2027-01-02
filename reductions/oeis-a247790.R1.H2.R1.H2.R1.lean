import OMAReductions.R_oeis_a247790_R1_H2_R1
import Mathlib

/-!
# `σ(r^e)` with `e + 1` not prime

Source: https://oeis.org/A247790

Step `oeis-a247790.R1.H2.R1.H2` asks that `σ(r^e) = 1 + r + ⋯ + r^e` is not prime. When `e + 1`
is not prime this holds for every `r ≥ 1`: for `e = 0` the sum is `1`, and otherwise with
`a` the least prime factor of `e + 1` (so `1 < a < e + 1`) the partial sum
`1 + r + ⋯ + r^(a-1)` divides `σ(r^e)`, is at least `a > 1`, and is smaller than `σ(r^e)`.
This case is settled here (`H1`, theorem `composite_exp`). The case `e + 1` prime, where
`σ(r^e) = Φ_(e+1)(r)` is a generalized repunit, remains as `H2`.
-/

namespace OMA.R_oeis_a247790_R1_H2_R1_H2_R1

open ArithmeticFunction

private lemma geom_dvd (r a : ℕ) : ∀ b : ℕ,
    (∑ i ∈ Finset.range a, r ^ i) ∣ ∑ i ∈ Finset.range (a * b), r ^ i
  | 0 => by simp
  | b + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add]
    refine dvd_add (geom_dvd r a b) ?_
    have h : ∑ x ∈ Finset.range a, r ^ (a * b + x) =
        r ^ (a * b) * ∑ x ∈ Finset.range a, r ^ x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => pow_add r (a * b) x
    rw [h]
    exact Dvd.intro_left _ rfl

private lemma le_geom (r m : ℕ) (hr : 0 < r) : m ≤ ∑ i ∈ Finset.range m, r ^ i := by
  calc m = ∑ _i ∈ Finset.range m, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.one_le_pow _ _ hr

private lemma geom_lt (r a c : ℕ) (hr : 0 < r) (h : a < c) :
    ∑ i ∈ Finset.range a, r ^ i < ∑ i ∈ Finset.range c, r ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show a + d + 1 = a + (d + 1) by omega, Finset.sum_range_add]
  have : 0 < ∑ x ∈ Finset.range (d + 1), r ^ (a + x) :=
    Finset.sum_pos (fun i _ => pow_pos hr _) ⟨0, by simp⟩
  omega

theorem geom_not_prime (r m : ℕ) (hr : 0 < r) (hm : ¬ m.Prime) :
    ¬ (∑ i ∈ Finset.range m, r ^ i).Prime := by
  intro hp
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m
    · exact Nat.not_prime_zero (by simpa using hp)
    · exact Nat.not_prime_one (by simpa using hp)
  · have ha2 : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
    have halt : m.minFac < m := (Nat.not_prime_iff_minFac_lt h).mp hm
    have hdvd := geom_dvd r m.minFac (m / m.minFac)
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd m)] at hdvd
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · have := le_geom r m.minFac hr
      omega
    · have := geom_lt r m.minFac m hr halt
      omega

/-- The case `e + 1` not prime. -/
def H1 : Prop :=
  ∀ p n r e : ℕ, p.Prime → Odd n → 1 < n → ¬ IsPrimePow n → r.Prime → Odd r →
    Even e → 2 * p - 1 = n ^ 2 → ArithmeticFunction.sigma 1 (n ^ 2) = r ^ e →
    (∏ q ∈ n.primeFactors.filter (fun q => q % 4 = 1), (2 * n.factorization q + 1)) % 4 ≠ 3 →
    ¬ (e + 1).Prime →
    ¬ (ArithmeticFunction.sigma 1 (r ^ e)).Prime

/-- The case `e + 1` prime. -/
def H2 : Prop :=
  ∀ p n r e : ℕ, p.Prime → Odd n → 1 < n → ¬ IsPrimePow n → r.Prime → Odd r →
    Even e → 2 * p - 1 = n ^ 2 → ArithmeticFunction.sigma 1 (n ^ 2) = r ^ e →
    (∏ q ∈ n.primeFactors.filter (fun q => q % 4 = 1), (2 * n.factorization q + 1)) % 4 ≠ 3 →
    (e + 1).Prime →
    ¬ (ArithmeticFunction.sigma 1 (r ^ e)).Prime

theorem composite_exp : H1 := by
  intro p n r e _ _ _ _ hr _ _ _ _ _ he
  rw [sigma_one_apply_prime_pow hr]
  exact geom_not_prime r (e + 1) hr.pos he

theorem main : H1 → H2 → OMA.R_oeis_a247790_R1_H2_R1.H2 := by
  intro h1 h2 p n r e hp hn hn1 hpp hr hro he h2p hσ hprod
  by_cases h : (e + 1).Prime
  · exact h2 p n r e hp hn hn1 hpp hr hro he h2p hσ hprod h
  · exact h1 p n r e hp hn hn1 hpp hr hro he h2p hσ hprod h

end OMA.R_oeis_a247790_R1_H2_R1_H2_R1
