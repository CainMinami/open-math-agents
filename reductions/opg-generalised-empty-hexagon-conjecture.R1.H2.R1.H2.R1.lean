import OMAReductions.R_opg_generalised_empty_hexagon_conjecture_R1_H2_R1

/-!
Refine H2 at ℓ = 608.
-/

namespace OMA.R_opg_generalised_empty_hexagon_conjecture_R1_H2_R1_H2_R1

open scoped Classical BigOperators
open OMA.S_opg_generalised_empty_hexagon_conjecture

def H1 : Prop :=
  ∀ ℓ : ℕ, 304 < ℓ → ℓ ≤ 608 → ∃ f : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), f ≤ P.card →
    (∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      ∃ S, OMA.S_opg_generalised_empty_hexagon_conjecture.IsEmptyHexagon P S

def H2 : Prop :=
  ∀ ℓ : ℕ, 608 < ℓ → ∃ f : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), f ≤ P.card →
    (∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      ∃ S, OMA.S_opg_generalised_empty_hexagon_conjecture.IsEmptyHexagon P S

theorem main : H1 → H2 → OMA.R_opg_generalised_empty_hexagon_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 ℓ hlo
  by_cases h : ℓ ≤ 608
  · exact h1 ℓ hlo h
  · exact h2 ℓ (Nat.lt_of_not_ge h)

end OMA.R_opg_generalised_empty_hexagon_conjecture_R1_H2_R1_H2_R1
