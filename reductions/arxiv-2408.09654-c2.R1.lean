import OMAStatements.S_arxiv_2408_09654_c2

-- Reduction arxiv-2408.09654-c2.R1 of Microlocal multiplicity of matroid Schubert varieties
-- Credit: @adavidzh

namespace OMA.R_arxiv_2408_09654_c2_R1
open OMA.S_arxiv_2408_09654_c2
open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), n % 2 = 0 → M.Loopless →
      0 ≤ microlocalMultiplicity M ∧
        ((∀ e f : Fin n, e ∈ M.E → f ∈ M.E → e ≠ f → M.Indep {e, f}) →
          (microlocalMultiplicity M = 0 ↔ ∃ e, M.IsColoop e))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), n % 2 ≠ 0 → M.Loopless →
      0 ≤ microlocalMultiplicity M ∧
        ((∀ e f : Fin n, e ∈ M.E → f ∈ M.E → e ≠ f → M.Indep {e, f}) →
          (microlocalMultiplicity M = 0 ↔ ∃ e, M.IsColoop e))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2408_09654_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n M
  by_cases hc : n % 2 = 0
  · exact @h1 n M hc
  · exact @h2 n M hc

end OMA.R_arxiv_2408_09654_c2_R1
