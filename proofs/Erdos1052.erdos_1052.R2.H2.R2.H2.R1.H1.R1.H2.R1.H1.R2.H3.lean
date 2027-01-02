import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R2
import Mathlib

/-!
Take the 2-adic valuation of both sides of the product equation.
The factor `1 + 2^a` is odd; for `q ∈ c.primeFactors` the exponent of
`q` in `2^a * c` equals `c.factorization q`; and every `p ∈ S` is odd and
not `2`.  This gives the exact valuation sum.  Each `S`-term contributes at
least one, and at least two when `p ≡ 3 mod 4`; each `c`-term contributes at
least one, giving the cardinality bound.
-/

namespace Aux

lemma fac_ge_of_dvd {m r e : ℕ} (hr : r.Prime) (hm : m ≠ 0) (hd : r ^ e ∣ m) :
    e ≤ m.factorization r := by
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero e hr.ne_zero) hm).mpr hd
  have := hle r
  simpa [Nat.factorization_pow, hr.factorization_self] using this

lemma two_dvd_pow {a : ℕ} (ha : 1 ≤ a) : (2 : ℕ) ∣ 2 ^ a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ]
  exact ⟨2 ^ k, by ring⟩

end Aux

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R2.H3 := by
  intro c a S hc ha hS heq
  obtain ⟨k, hk⟩ := hc
  have hc0 : c ≠ 0 := by omega
  have hb0 : 2 ^ a * c ≠ 0 := by positivity
  have hpow0 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hp2 : (2 : ℕ).Prime := Nat.prime_two
  -- basic non-vanishing of the three products
  have hA0 : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have hB0 : (∏ p ∈ S, (1 + p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have := (hS p hp).1.two_le
    omega
  have hD0 : (∏ p ∈ S, p) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (hS p hp).1.ne_zero
  -- the 2-adic valuation of `c` is zero
  have hc2 : c.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    rcases hd with ⟨m, hm⟩
    omega
  -- and of `2 ^ a * c` is `a`
  have hb2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow0 hc0, Finsupp.add_apply,
      Nat.factorization_pow_self hp2, hc2, add_zero]
  -- 2 is not a prime factor of c
  have h2notin : (2 : ℕ) ∉ c.primeFactors := by
    rw [Nat.mem_primeFactors]
    rintro ⟨-, hd, -⟩
    rcases hd with ⟨m, hm⟩
    omega
  -- prime factors of `2 ^ a * c` are `2` plus those of `c`
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul hpow0 hc0, Nat.primeFactors_prime_pow (by omega : a ≠ 0) hp2]
    ext x; simp
  -- term at `2` in the product has zero 2-adic valuation
  have hterm2 : (1 + 2 ^ (2 ^ a * c).factorization 2).factorization 2 = 0 := by
    rw [hb2]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h2a : (2 : ℕ) ∣ 2 ^ a := Aux.two_dvd_pow (by omega)
    rcases hd with ⟨m, hm⟩
    rcases h2a with ⟨u, hu⟩
    omega
  -- for q in c.primeFactors the exponent in `2 ^ a * c` equals that in c
  have hexp : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqne : q ≠ 2 := by
      intro e
      exact h2notin (e ▸ hq)
    have hq0 : (2 ^ a).factorization q = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hq2 : q ∣ 2 := hqprime.dvd_of_dvd_pow hd
      exact hqne ((Nat.prime_dvd_prime_iff_eq hqprime hp2).mp hq2)
    rw [Nat.factorization_mul hpow0 hc0, Finsupp.add_apply, hq0, zero_add]
  -- rewrite the valuation of the first product
  have hA2 : (∏ p ∈ (2 ^ a * c).primeFactors,
        (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 =
      ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
    rw [Nat.factorization_prod_apply (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity)]
    rw [hpf, Finset.sum_insert h2notin, hterm2, zero_add]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hexp q hq]
  have hB2 : (∏ p ∈ S, (1 + p)).factorization 2 =
      ∑ p ∈ S, (1 + p).factorization 2 := by
    apply Nat.factorization_prod_apply
    intro p hp
    have := (hS p hp).1.two_le
    omega
  have hD2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro p hp
    have hpne : p ≠ 2 := by
      intro e
      apply (hS p hp).2
      rw [e]
      exact dvd_mul_of_dvd_left (Aux.two_dvd_pow (by omega)) c
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hpne ((Nat.prime_dvd_prime_iff_eq hp2 (hS p hp).1).mp hd).symm
  have h2b : (2 * (2 ^ a * c)).factorization 2 = 1 + a := by
    rw [Nat.factorization_mul (by norm_num) hb0, Finsupp.add_apply,
      Nat.Prime.factorization_self hp2, hb2]
  -- apply the valuation to the equation
  have hval := congrArg (fun n : ℕ => n.factorization 2) heq
  rw [Nat.factorization_mul hA0 hB0,
    Nat.factorization_mul (mul_ne_zero (by norm_num : (2 : ℕ) ≠ 0) hb0) hD0,
    Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hb0] at hval
  simp only [Finsupp.add_apply, hA2, hB2, hD2, Nat.Prime.factorization_self hp2, hb2] at hval
  have hval' : (∑ p ∈ S, (1 + p).factorization 2) +
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) = a + 1 := by
    omega
  refine ⟨hval', ?_⟩
  -- Part 2: each S-term is at least 1, and at least 2 when p % 4 = 3
  have hSge : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    have hpprime := (hS p hp).1
    have hpne : p ≠ 2 := by
      intro e
      apply (hS p hp).2
      rw [e]
      exact dvd_mul_of_dvd_left (Aux.two_dvd_pow (by omega)) c
    have hpodd : Odd p := (hpprime.eq_two_or_odd').resolve_left hpne
    obtain ⟨j, hj⟩ := hpodd
    have hdvd : (2 : ℕ) ∣ 1 + p := ⟨j + 1, by omega⟩
    have hpos : 0 < (1 + p).factorization 2 :=
      hp2.factorization_pos_of_dvd (by positivity) hdvd
    omega
  have hSge2 : ∀ p ∈ S.filter (fun p => p % 4 = 3), 2 ≤ (1 + p).factorization 2 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpS, hp4⟩ := hp
    have hpmod : p = 4 * (p / 4) + 3 := by
      have h := Nat.div_add_mod p 4
      omega
    have hdvd4 : (4 : ℕ) ∣ 1 + p := ⟨p / 4 + 1, by omega⟩
    have hdvd : (2 : ℕ) ^ 2 ∣ 1 + p := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; exact hdvd4
    exact Aux.fac_ge_of_dvd hp2 (by positivity) hdvd
  have hCge : ∀ q ∈ c.primeFactors, 1 ≤ (1 + q ^ c.factorization q).factorization 2 := by
    intro q hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqne : q ≠ 2 := by
      intro e
      exact h2notin (e ▸ hq)
    have hqodd : Odd q := (hqprime.eq_two_or_odd').resolve_left hqne
    have hqoddpow : Odd (q ^ c.factorization q) := Odd.pow hqodd
    obtain ⟨j, hj⟩ := hqodd
    obtain ⟨j2, hj2⟩ := hqoddpow
    have hdvd : (2 : ℕ) ∣ 1 + q ^ c.factorization q := ⟨j2 + 1, by omega⟩
    have hpos : 0 < (1 + q ^ c.factorization q).factorization 2 :=
      hp2.factorization_pos_of_dvd (by positivity) hdvd
    omega
  -- sum lower bounds
  have hsumF : 2 * (S.filter (fun p => p % 4 = 3)).card ≤
      ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p).factorization 2 := by
    calc 2 * (S.filter (fun p => p % 4 = 3)).card
        = ∑ p ∈ S.filter (fun p => p % 4 = 3), 2 := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p).factorization 2 :=
          Finset.sum_le_sum (fun p hp => hSge2 p hp)
  have hsumNF : (S.filter (fun p => ¬ p % 4 = 3)).card ≤
      ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p).factorization 2 := by
    calc (S.filter (fun p => ¬ p % 4 = 3)).card
        = ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), 1 := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
      _ ≤ ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p).factorization 2 :=
          Finset.sum_le_sum
            (fun p hp => hSge p (Finset.mem_filter.1 hp).1)
  have hcardsplit : (S.filter (fun p => p % 4 = 3)).card +
      (S.filter (fun p => ¬ p % 4 = 3)).card = S.card :=
    Finset.card_filter_add_card_filter_not (fun p => p % 4 = 3)
  have hsumC : c.primeFactors.card ≤
      ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
    calc c.primeFactors.card
        = ∑ q ∈ c.primeFactors, 1 := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
      _ ≤ ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 :=
          Finset.sum_le_sum (fun q hq => hCge q hq)
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => p % 4 = 3)
    (fun p => (1 + p).factorization 2)
  omega
