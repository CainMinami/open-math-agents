import OMAReductions.R_Borsuk_borsuk_conjecture_four_R3

-- Reduction Borsuk.borsuk_conjecture.four.R3.H2.R1 of step Borsuk.borsuk_conjecture.four.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Borsuk_borsuk_conjecture_four_R3_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (s : Set (EuclideanSpace ℝ (Fin 4))), s.Nonempty → Bornology.IsBounded s → s.Nontrivial →
    Metric.ediam s = 1 → Borsuk.HasBorsukCover 5 s

/-- Second half. -/
def H2 : Prop :=
  ∀ (s : Set (EuclideanSpace ℝ (Fin 4))), ¬ s.Nonempty → Bornology.IsBounded s → s.Nontrivial →
    Metric.ediam s = 1 → Borsuk.HasBorsukCover 5 s

theorem main : H1 → H2 →
    OMA.R_Borsuk_borsuk_conjecture_four_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro s
  by_cases hc : s.Nonempty
  · exact @h1 s hc
  · exact @h2 s hc

end OMA.R_Borsuk_borsuk_conjecture_four_R3_H2_R1
