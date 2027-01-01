import OMAStatements.S_opg_crossing_sequences

-- Reduction opg-crossing-sequences.R3 of Crossing sequences
-- Credit: @adavidzh

namespace OMA.R_opg_crossing_sequences_R3
open OMA.S_opg_crossing_sequences
open AlgebraicTopology

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℕ), n % 2 = 0 → StrictAnti a → a (Fin.last n) = 0 →
      ∀ kind : SurfaceKind, ∃ (v : ℕ) (G : SimpleGraph (Fin v)),
        ∀ i : Fin (n + 1), HasCrossingNumber G kind i.val (a i)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℕ), n % 2 ≠ 0 → StrictAnti a → a (Fin.last n) = 0 →
      ∀ kind : SurfaceKind, ∃ (v : ℕ) (G : SimpleGraph (Fin v)),
        ∀ i : Fin (n + 1), HasCrossingNumber G kind i.val (a i)

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_crossing_sequences.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n a
  by_cases hc : n % 2 = 0
  · exact @h1 n a hc
  · exact @h2 n a hc

end OMA.R_opg_crossing_sequences_R3
