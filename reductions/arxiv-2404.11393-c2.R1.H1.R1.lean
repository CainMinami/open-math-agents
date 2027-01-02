import OMAReductions.R_arxiv_2404_11393_c2_R1

-- Reduction arxiv-2404.11393-c2.R1.H1.R1 of step arxiv-2404.11393-c2.R1.H1
-- Splits the weak malnormality equivalence into the forward implication (direct factor obstructs weak malnormality) and the open converse.

namespace OMA.R_arxiv_2404_11393_c2_R1_H1_R1

open OMA.S_arxiv_2404_11393_c2

/-- Forward implication: a weakly malnormal standard parabolic subgroup contains no direct factor. -/
def H1 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B) (S : Set B), Nonempty B → S ≠ Set.univ →
    IsWeaklyMalnormal (parabolic M S) → ¬ ∃ T : Set B, T ⊆ S ∧ IsDirectFactor M T

/-- Converse (open direction): absence of a direct factor implies weak malnormality. -/
def H2 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B) (S : Set B), Nonempty B → S ≠ Set.univ →
    (¬ ∃ T : Set B, T ⊆ S ∧ IsDirectFactor M T) → IsWeaklyMalnormal (parabolic M S)

theorem main : H1 → H2 → OMA.R_arxiv_2404_11393_c2_R1.H1 := by
  intro h1 h2 B _inst M S hne hS
  exact ⟨@h1 B _inst M S hne hS, @h2 B _inst M S hne hS⟩

end OMA.R_arxiv_2404_11393_c2_R1_H1_R1
