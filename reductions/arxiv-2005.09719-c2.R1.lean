import OMAStatements.S_arxiv_2005_09719_c2

-- Reduction arxiv-2005.09719-c2.R1 of Balance constants for Coxeter groups
-- Credit: @adavidzh

namespace OMA.R_arxiv_2005_09719_c2_R1
open OMA.S_arxiv_2005_09719_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (B W : Type) [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), Nonempty B → (∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) →
      ∀ C : Finset W, 2 ≤ C.card → IsLeftConvex cs C →
        ∃ t : W, cs.IsReflection t ∧
          C.card ≤ 3 * (withInversion cs C t).card ∧
          3 * (withInversion cs C t).card ≤ 2 * C.card

/-- Second half. -/
def H2 : Prop :=
  ∀ (B W : Type) [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), ¬ Nonempty B → (∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) →
      ∀ C : Finset W, 2 ≤ C.card → IsLeftConvex cs C →
        ∃ t : W, cs.IsReflection t ∧
          C.card ≤ 3 * (withInversion cs C t).card ∧
          3 * (withInversion cs C t).card ≤ 2 * C.card

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2005_09719_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro B W _inst1 _inst2 M cs
  by_cases hc : Nonempty B
  · exact @h1 B W _inst1 _inst2 M cs hc
  · exact @h2 B W _inst1 _inst2 M cs hc

end OMA.R_arxiv_2005_09719_c2_R1
