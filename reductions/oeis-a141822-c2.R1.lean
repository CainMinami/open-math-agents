import OMAStatements.S_oeis_a141822_c2

-- Reduction oeis-a141822-c2.R1 of A141822: Maximum term in the continued fraction of A141821(n)/n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a141822_c2_R1
open OMA.S_oeis_a141822_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (N0 : ℕ), N0 % 2 = 0 ∧ ∀ n : ℕ, N0 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 2

/-- Second half. -/
def H2 : Prop :=
  ∃ (N0 : ℕ), N0 % 2 ≠ 0 ∧ ∀ n : ℕ, N0 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a141822_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N0, _hc, hrest⟩
  exact ⟨N0, hrest⟩

end OMA.R_oeis_a141822_c2_R1
