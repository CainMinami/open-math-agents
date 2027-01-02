import OMAStatements.S_opg_star_chromatic_index_of_complete_graphs

-- Reduction opg-star-chromatic-index-of-complete-graphs.R3 of Star chromatic index of complete graphs
-- Credit: @adavidzh

namespace OMA.R_opg_star_chromatic_index_of_complete_graphs_R3
open OMA.S_opg_star_chromatic_index_of_complete_graphs

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ ∀ n : ℕ, ∃ col : Sym2 (Fin n) → Fin (C * n), IsStarEdgeColoring col

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ ∀ n : ℕ, ∃ col : Sym2 (Fin n) → Fin (C * n), IsStarEdgeColoring col

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_star_chromatic_index_of_complete_graphs.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_opg_star_chromatic_index_of_complete_graphs_R3
