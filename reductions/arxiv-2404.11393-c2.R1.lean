import OMAStatements.S_arxiv_2404_11393_c2

-- Reduction arxiv-2404.11393-c2.R1 of Acylindrical hyperbolicity for Artin groups with a visual splitting
-- Credit: @adavidzh

namespace OMA.R_arxiv_2404_11393_c2_R1
open OMA.S_arxiv_2404_11393_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B) (S : Set B), Nonempty B → S ≠ Set.univ →
    (IsWeaklyMalnormal (parabolic M S) ↔ ¬ ∃ T : Set B, T ⊆ S ∧ IsDirectFactor M T)

/-- Second half. -/
def H2 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B) (S : Set B), ¬ Nonempty B → S ≠ Set.univ →
    (IsWeaklyMalnormal (parabolic M S) ↔ ¬ ∃ T : Set B, T ⊆ S ∧ IsDirectFactor M T)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2404_11393_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro B _inst1 M S
  by_cases hc : Nonempty B
  · exact @h1 B _inst1 M S hc
  · exact @h2 B _inst1 M S hc

end OMA.R_arxiv_2404_11393_c2_R1
