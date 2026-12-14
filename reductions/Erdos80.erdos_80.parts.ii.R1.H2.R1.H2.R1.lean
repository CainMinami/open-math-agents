import OMAReductions.R_Erdos80_erdos_80_parts_ii_R1_H2_R1

/-!
# Extremal Turán Boundary (`c = 1 / 4`) vs. Sub-Extremal Regime (`0 < c < 1 / 4`) Split for `Erdos80.erdos_80.parts.ii.R1.H2.R1.H2`

Splits the sole remaining open leaf `OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1.H2` between the exact
Turán density boundary `c = 1 / 4` and the strictly sub-extremal regime `0 < c < 1 / 4`:
- `H1`: exact boundary density `c = 1 / 4`;
- `H2`: strictly sub-extremal densities `0 < c < 1 / 4`.
-/

namespace OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1_H2_R1

open Erdos80 Filter SimpleGraph

/-- Exact Turán boundary density `c = 1 / 4`. -/
def H1 : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
    (∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, Admissible (1 / 4) G) ∧
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Admissible (1 / 4) G →
      n < 2 ^ (M * bookNumber G))

/-- Strictly sub-extremal densities `0 < c < 1 / 4`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 4 → ∃ M : ℕ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
    (∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, Admissible c G) ∧
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Admissible c G →
      n < 2 ^ (M * bookNumber G))

theorem main : H1 → H2 → OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1.H2 := by
  intro hbd hsub c hc hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hbd
  · exact hsub c hc hlt

end OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1_H2_R1
