import OMAReductions.R_oeis_a092356_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a092356_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro k m t hk hm ht a b h
  have hk0 : k ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hb : b % 2 = 1 := by
    unfold b
    split
    · decide
    · have hd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega
  have hb0 : b ≠ 0 := by omega
  have ha : (2 : ℕ) ^ a ≠ 0 := by positivity
  have he : b * t = k * 2 ^ a * m := by
    apply Nat.eq_of_factorization_eq (mul_ne_zero hb0 ht.ne') (mul_ne_zero (mul_ne_zero hk0 ha) hm0)
    intro q
    rw [Nat.factorization_mul hb0 ht.ne', Nat.factorization_mul (mul_ne_zero hk0 ha) hm0,
      Nat.factorization_mul hk0 ha, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
    by_cases hq : q = 2
    · subst q
      rw [Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ b by omega),
        Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ k by omega),
        Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ m by omega),
        Nat.factorization_pow_self Nat.prime_two]
      simp [a]
    · simpa [Nat.prime_two.factorization_pow, Finsupp.single_apply, Ne.symm hq] using h q hq
  by_cases hzero : a = 0
  · left
    simpa [b, hzero] using he
  · right
    exact ⟨by omega, by simpa [b, hzero] using he⟩
