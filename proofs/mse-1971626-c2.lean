import OMAStatements.S_mse_1971626_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1971626_c2.main := by
  intro n hn h
  have h4 : 4 ∣ n := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
    · -- n = k + k
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | hk2
      · exact ⟨j, by omega⟩
      · exfalso
        have hk0 : 0 < k := by omega
        have hc : Nat.Coprime 2 k := (Nat.coprime_two_left).2 hk2
        have : k.totient = n.totient := by
          rw [show n = 2 * k by omega, Nat.totient_mul hc, Nat.totient_two, one_mul]
        have := h k this
        omega
    · exfalso
      have hc : Nat.Coprime 2 n := (Nat.coprime_two_left).2 hodd
      have : (2 * n).totient = n.totient := by
        rw [Nat.totient_mul hc, Nat.totient_two, one_mul]
      have := h _ this
      omega
  have h9 : 9 ∣ n := by
    obtain ⟨k, rfl⟩ : 2 ∣ n := dvd_trans (by norm_num) h4
    have hk2 : 2 ∣ k := by omega
    have hk0 : 0 < k := by omega
    by_cases h3 : 3 ∣ 2 * k
    · obtain ⟨j, hj⟩ := h3
      by_contra h9
      have hj3 : ¬ 3 ∣ j := by
        rintro ⟨i, rfl⟩; exact h9 ⟨i, by omega⟩
      have hj2 : 2 ∣ j := by omega
      have hj0 : 0 < j := by omega
      have hc : Nat.Coprime 3 j := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hj3
      have e1 : (2 * k).totient = 2 * j.totient := by
        rw [hj, Nat.totient_mul hc, Nat.totient_prime Nat.prime_three]
      have e2 : (2 * j).totient = 2 * j.totient :=
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two hj2
      have := h (2 * j) (by rw [e1, e2])
      omega
    · exfalso
      have hk3 : ¬ 3 ∣ k := fun hh => h3 (dvd_mul_of_dvd_right hh 2)
      have hc : Nat.Coprime 3 k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk3
      have e1 : (3 * k).totient = 2 * k.totient := by
        rw [Nat.totient_mul hc, Nat.totient_prime Nat.prime_three]
      have e2 : (2 * k).totient = 2 * k.totient :=
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two hk2
      have := h (3 * k) (by rw [e1, e2])
      omega
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h4 h9
