import OMAStatements.S_oeis_a182145_c2

-- Reduction oeis-a182145-c2.R1 of A182145: XOR(d1,d2), where d1 and d2 are the difference between consecutive primes given in binary.
-- Credit: @adavidzh

namespace OMA.R_oeis_a182145_c2_R1
open OMA.S_oeis_a182145_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (N₀ : ℕ), N₀ % 2 = 0 ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ v : ℕ, v < 60 → v ≠ 30 → freq N v < freq N 30

/-- Second half. -/
def H2 : Prop :=
  ∃ (N₀ : ℕ), N₀ % 2 ≠ 0 ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ v : ℕ, v < 60 → v ≠ 30 → freq N v < freq N 30

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a182145_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N₀, _hc, hrest⟩
  exact ⟨N₀, hrest⟩

end OMA.R_oeis_a182145_c2_R1
