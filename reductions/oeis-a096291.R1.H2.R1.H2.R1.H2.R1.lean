import OMAReductions.R_oeis_a096291_R1_H2_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Refine the tail oeis-a096291.R1.H2.R1.H2.R1.H2 (n > 600) at n = 4954. The block 600 < n ≤ 4954 is settled by a
-- single witness (filed as a separate step proof); the tail n > 4954 keeps the open content.

namespace OMA.R_oeis_a096291_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a096291

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 4954 → a n = a (n + 1) →
    ∃ m : ℕ, n < m ∧ 0 < m ∧ a m = a (m + 1)

def H2 : Prop :=
  ∀ n : ℕ, 4954 < n → a n = a (n + 1) →
    ∃ m : ℕ, n < m ∧ 0 < m ∧ a m = a (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a096291_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4954
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a096291_R1_H2_R1_H2_R1_H2_R1
