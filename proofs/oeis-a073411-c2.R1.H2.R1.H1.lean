import OMAReductions.R_oeis_a073411_c2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a073411_c2_R1_H2_R1.H1 := by
  intro k _ he hp
  refine ⟨(k + 1) ^ 2, ⟨?_, k + 1, k + 1, hp, hp, sq (k + 1)⟩, ?_⟩
  · obtain ⟨j, rfl⟩ := he
    exact Odd.pow ⟨j, by ring⟩
  · rw [Nat.totient_prime_pow hp (by norm_num)]
    have e : (k + 1) ^ (2 - 1) * (k + 1 - 1) = (k + 1) * k := by simp
    rw [e, show (k + 1) ^ 2 = (k + 1) * k + (k + 1) by ring, Nat.add_sub_cancel_left]
    simp
