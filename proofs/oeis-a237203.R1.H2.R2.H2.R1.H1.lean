import OMAReductions.R_oeis_a237203_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a237203_R1_H2_R2_H2_R1.H1 := by
  intro n a k w _ _ ha he hk hb hc
  have hsub : n - k = 2^a := by rw [he]; exact Nat.add_sub_cancel _ _
  refine ⟨k, hk, hb, ?_⟩
  rw [hsub]
  rcases hc with ⟨ht, c, rfl⟩ | ⟨ht, c, rfl⟩
  · rw [Nat.totient_prime_pow_succ Nat.prime_two (2 * c), ht,
      show (2:ℕ) - 1 = 1 from rfl, mul_one]
    exact ⟨w * 2^c, by ring⟩
  · obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
    have hx : e + 1 + (e + 1) = (2 * e + 1) + 1 := by omega
    rw [hx, Nat.totient_prime_pow_succ Nat.prime_two (2 * e + 1), ht,
      show (2:ℕ) - 1 = 1 from rfl, mul_one]
    exact ⟨w * 2^(e+1), by ring⟩
