import OMAStatements.S_mo_270479

-- Reduction mo-270479.R1 of Heuristic arguments regarding Sheehan's conjecture?
-- Credit: @adavidzh

namespace OMA.R_mo_270479_R1
open OMA.S_mo_270479

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n % 2 = 0 → G.IsRegularOfDegree 4 →
    ¬ ∃! C, C ∈ hamCycles G

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n % 2 ≠ 0 → G.IsRegularOfDegree 4 →
    ¬ ∃! C, C ∈ hamCycles G

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_270479.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n G _inst2
  by_cases hc : n % 2 = 0
  · exact @h1 n G _inst2 hc
  · exact @h2 n G _inst2 hc

end OMA.R_mo_270479_R1
