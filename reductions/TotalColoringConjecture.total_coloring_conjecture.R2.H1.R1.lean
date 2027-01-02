import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R2

-- Reduction TotalColoringConjecture.total_coloring_conjecture.R2.H1.R1 of step TotalColoringConjecture.total_coloring_conjecture.R2.H1
-- Credit: @adavidzh


namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R2_H1_R1

open SimpleGraph
open OMA.R_TotalColoringConjecture_total_coloring_conjecture_R2

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), Nonempty V → Even d → G.IsRegularOfDegree d → G.TotalColorable (d + 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), ¬ Nonempty V → Even d → G.IsRegularOfDegree d → G.TotalColorable (d + 2)

theorem main : H1 → H2 →
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_R2.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4 d
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 d hc
  · exact @h2 V _inst1 _inst2 G _inst4 d hc

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R2_H1_R1
