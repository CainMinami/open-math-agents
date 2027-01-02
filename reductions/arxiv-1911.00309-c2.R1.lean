import OMAStatements.S_arxiv_1911_00309_c2

-- Reduction arxiv-1911.00309-c2.R1 of Characterizing NIP henselian fields
-- Credit: @adavidzh

namespace OMA.R_arxiv_1911_00309_c2_R1
open OMA.S_arxiv_1911_00309_c2
open FirstOrder

/-- First half. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] [FirstOrder.Ring.CompatibleRing K], Nonempty K → IsNIP K →
      IsSepClosed K ∨ IsRealClosed K ∨
        ∃ A : ValuationSubring K, A ≠ ⊤ ∧ HenselianLocalRing A

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] [FirstOrder.Ring.CompatibleRing K], ¬ Nonempty K → IsNIP K →
      IsSepClosed K ∨ IsRealClosed K ∨
        ∃ A : ValuationSubring K, A ≠ ⊤ ∧ HenselianLocalRing A

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1911_00309_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 _inst3
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 _inst2 _inst3 hc
  · exact @h2 K _inst1 _inst2 _inst3 hc

end OMA.R_arxiv_1911_00309_c2_R1
