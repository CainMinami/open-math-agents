import OMAStatements.S_arxiv_2306_10387_c2

-- Reduction arxiv-2306.10387-c2.R1 of Projective and external saturation problem for posets
-- Credit: @adavidzh

namespace OMA.R_arxiv_2306_10387_c2_R1
open OMA.S_arxiv_2306_10387_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P] [Nonempty P], Nonempty P → ∃ C : ℕ, ∀ n : ℕ,
      ∃ N : ℕ, n ≤ N ∧ ∃ F : Finset (Finset (Fin N)),
        IsExternalSaturated P n F ∧ F.card ≤ C

/-- Second half. -/
def H2 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P] [Nonempty P], ¬ Nonempty P → ∃ C : ℕ, ∀ n : ℕ,
      ∃ N : ℕ, n ≤ N ∧ ∃ F : Finset (Finset (Fin N)),
        IsExternalSaturated P n F ∧ F.card ≤ C

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2306_10387_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro P _inst1 _inst2 _inst3
  by_cases hc : Nonempty P
  · exact @h1 P _inst1 _inst2 _inst3 hc
  · exact @h2 P _inst1 _inst2 _inst3 hc

end OMA.R_arxiv_2306_10387_c2_R1
