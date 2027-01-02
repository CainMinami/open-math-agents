import OMAStatements.S_wp_representation_c2

-- Reduction wp-representation-c2.R1 of Graphs needing more than ⌊n/2⌋ copies of each letter in a word-representant
-- Credit: @adavidzh

namespace OMA.R_wp_representation_c2_R1
open OMA.S_wp_representation_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 4 ≤ n → ∀ G : SimpleGraph (Fin n),
      (∃ k : ℕ, 1 ≤ k ∧ ∃ w : List (Fin n), KRepresents G k w) →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ n / 2 ∧ ∃ w : List (Fin n), KRepresents G k w

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 4 ≤ n → ∀ G : SimpleGraph (Fin n),
      (∃ k : ℕ, 1 ≤ k ∧ ∃ w : List (Fin n), KRepresents G k w) →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ n / 2 ∧ ∃ w : List (Fin n), KRepresents G k w

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_representation_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_wp_representation_c2_R1
