import OMAStatements.S_mo_419579_c2

-- Reduction mo-419579-c2.R1 of Computing the number of ways to delete vertices sequentially without disconnecting a graph
-- Credit: @adavidzh

namespace OMA.R_mo_419579_c2_R1
open OMA.S_mo_419579_c2
open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] [Hashable V] (G : SimpleGraph V) [DecidableRel G.Adj], Nonempty V → G.Connected →
      ∀ vs : List V, vs.Nodup → vs.toFinset = univ →
      ((sweepouts G vs).card : ℚ) = countByIndependentSets G vs

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] [Hashable V] (G : SimpleGraph V) [DecidableRel G.Adj], ¬ Nonempty V → G.Connected →
      ∀ vs : List V, vs.Nodup → vs.toFinset = univ →
      ((sweepouts G vs).card : ℚ) = countByIndependentSets G vs

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_419579_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 _inst3 G _inst5
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 _inst3 G _inst5 hc
  · exact @h2 V _inst1 _inst2 _inst3 G _inst5 hc

end OMA.R_mo_419579_c2_R1
