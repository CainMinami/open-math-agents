import OMAStatements.S_opg_partitioning_edge_connectivity

-- Reduction opg-partitioning-edge-connectivity.R4 of Partitioning edge-connectivity
-- Credit: @adavidzh

namespace OMA.R_opg_partitioning_edge_connectivity_R4
open OMA.S_opg_partitioning_edge_connectivity

/-- First half. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V), a % 2 = 0 → (∀ e, ¬ (ends e).IsDiag) → EdgeConn (a + b + 2) ends Set.univ →
        ∃ A : Set E, EdgeConn a ends A ∧ EdgeConn b ends Aᶜ

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V), a % 2 ≠ 0 → (∀ e, ¬ (ends e).IsDiag) → EdgeConn (a + b + 2) ends Set.univ →
        ∃ A : Set E, EdgeConn a ends A ∧ EdgeConn b ends Aᶜ

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_partitioning_edge_connectivity.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b V E _inst2 _inst3 ends
  by_cases hc : a % 2 = 0
  · exact @h1 a b V E _inst2 _inst3 ends hc
  · exact @h2 a b V E _inst2 _inst3 ends hc

end OMA.R_opg_partitioning_edge_connectivity_R4
