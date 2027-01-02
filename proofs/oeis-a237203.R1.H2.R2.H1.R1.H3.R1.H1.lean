import OMAReductions.R_oeis_a237203_R1_H2_R2_H1_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a237203_R1_H2_R2_H1_R1_H3_R1.H1 := by
  intro m a k w hm _ ha he hk hb hc r
  have h0 : 0 < Nat.log 2 (4*m) := Nat.log_pos (by norm_num) (by omega)
  have hr : 1 ≤ (Nat.log 2 (4*m))^2 := pow_pos h0 2
  have hsub : m - k = 2^a := by rw [he]; exact Nat.add_sub_cancel _ _
  have hp : 0 < 2^a := by positivity
  have hlt : k < m := by omega
  rcases hc with ⟨ht, c, rfl⟩ | ⟨ht, c, rfl⟩
  · obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
    refine ⟨k, 1, w, 2^e, hk, hlt, hb, hr, Or.inl ⟨by rw [ht]; ring, ?_⟩⟩
    have hx : e + 1 + (e + 1) = (2 * e + 1) + 1 := by omega
    rw [hx] at hsub
    rw [hsub, Nat.totient_prime_pow_succ Nat.prime_two (2 * e + 1)]
    norm_num; ring
  · refine ⟨k, 1, w, 2^c, hk, hlt, hb, hr, Or.inr ⟨by rw [ht], ?_⟩⟩
    rw [hsub, Nat.totient_prime_pow_succ Nat.prime_two (2 * c)]
    norm_num; ring
