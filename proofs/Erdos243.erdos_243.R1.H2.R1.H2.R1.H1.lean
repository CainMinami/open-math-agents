import OMAReductions.R_Erdos243_erdos_243_R1_H2_R1_H2_R1

-- Step Erdos243.erdos_243.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos243.erdos_243.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (a c d : ℕ → ℕ), a 1 ≤ 1 → StrictMono a →     (∀ n, 0 < c n) →     (∀ n, 0 < d n) →     (∀ n, c (n + 1) + d n = a n * c n) →     (∀ n, d (n + 1) = a n * d n) →     (∀ k : ℕ, ∃ N, ∀ n ≥ N,       k * (c (n + 1) - c n) < c n ∧ k * (c n - c (n + 1)) < c n) →     (∀ N, ∃ n ≥ N, a (n + 1) < a n * a n - a n + 1) →     (∀ N, ∃ n ≥ N, a n * a n - a n + 1 < a (n + 1)) →     ¬ (∀ B, ∃ N, ∀ n ≥ N, B < c n)

theorem OMA.solution : OMA.R_Erdos243_erdos_243_R1_H2_R1_H2_R1.H1 := by
  intro a c d h m _ p e
  have := m Nat.one_pos
  have t := e 0
  rw [show a 0 = 0 by omega, zero_mul] at t
  have := p 0
  omega
