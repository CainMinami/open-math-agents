import OMAReductions.R_Erdos828_erdos_828_R2_H2_R1_H2_R1

/-!
The case k = 1. Take a prime n with max N 3 ≤ n. Then n is odd and n ≥ 1, and
totient n = n - 1 divides n - 1.
Credit: @marcellantal
-/

theorem OMA.solution : OMA.R_Erdos828_erdos_828_R2_H2_R1_H2_R1.H1 := by
  intro k _ hk N
  subst hk
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (max N 3)
  have h3 : 3 ≤ p := le_trans (le_max_right _ _) hNp
  refine ⟨p, le_trans (le_max_left _ _) hNp, by omega, hp.odd_of_ne_two (by omega), ?_⟩
  rw [Nat.totient_prime hp]
