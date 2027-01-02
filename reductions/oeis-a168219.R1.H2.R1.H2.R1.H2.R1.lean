import OMAReductions.R_oeis_a168219_R1_H2_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Refine the tail oeis-a168219.R1.H2.R1.H2.R1.H2 (n > 600) at n = 2991. The block 600 < n ≤ 2991 is settled by a
-- single witness (filed as a separate step proof); the tail n > 2991 keeps the open content.

namespace OMA.R_oeis_a168219_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a168219

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 2991 → n ∈ a168219Set → ∃ m : ℕ, n < m ∧ m ∈ a168219Set

def H2 : Prop :=
  ∀ n : ℕ, 2991 < n → n ∈ a168219Set → ∃ m : ℕ, n < m ∧ m ∈ a168219Set

theorem main : H1 → H2 → OMA.R_oeis_a168219_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2991
  · exact h1 n hlo h
  · exact h2 n (by omega)

end OMA.R_oeis_a168219_R1_H2_R1_H2_R1_H2_R1
