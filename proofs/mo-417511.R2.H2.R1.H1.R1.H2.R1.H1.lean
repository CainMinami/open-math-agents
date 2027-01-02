import OMAReductions.R_mo_417511_R2_H2_R1_H1_R1_H2_R1

-- Odd squares 302 < n ≤ 604 are p^2 for a prime p ≤ 23, and a prime sits between φ(p^2) and p^2.
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_417511_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro n _ hhi _ _ hsq _ _
  obtain ⟨p, hp, rfl⟩ := hsq
  have htot : (p ^ 2).totient = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by norm_num)]
    ring
  rw [htot]
  have hp2 : 2 ≤ p := hp.two_le
  have hp24 : p ≤ 24 := by nlinarith
  have key : ∀ q : ℕ, q.Prime → p * (p - 1) + 1 ≤ q → q < p ^ 2 →
      ∃ m : ℕ, 1 ≤ m ∧ m < p ^ 2 ∧ p * (p - 1) ≤ m.totient := by
    intro q hq h1 h2
    refine ⟨q, hq.one_lt.le, h2, ?_⟩
    rw [Nat.totient_prime hq]
    omega
  interval_cases p
  all_goals try (revert hp; norm_num; done)
  · exact key 3 (by norm_num) (by norm_num) (by norm_num)
  · exact key 7 (by norm_num) (by norm_num) (by norm_num)
  · exact key 23 (by norm_num) (by norm_num) (by norm_num)
  · exact key 47 (by norm_num) (by norm_num) (by norm_num)
  · exact key 113 (by norm_num) (by norm_num) (by norm_num)
  · exact key 167 (by norm_num) (by norm_num) (by norm_num)
  · exact key 283 (by norm_num) (by norm_num) (by norm_num)
  · exact key 347 (by norm_num) (by norm_num) (by norm_num)
  · exact key 509 (by norm_num) (by norm_num) (by norm_num)
