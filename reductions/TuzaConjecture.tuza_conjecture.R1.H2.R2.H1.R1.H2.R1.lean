import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R2_H1_R1

-- Reduction TuzaConjecture.tuza_conjecture.R1.H2.R2.H1.R1.H2.R1 of step TuzaConjecture.tuza_conjecture.R1.H2.R2.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R2_H1_R1_H2_R1

open TuzaConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → 10 < Fintype.card V → 2 ≤ trianglePackingNumber G →
    3 * trianglePackingNumber G < {T : Finset V | G.IsNClique 3 T}.ncard →
    (¬ ∃ color : Finset V → Fin 4,
      ∀ T U : Finset V, G.IsNClique 3 T → G.IsNClique 3 U → T ≠ U →
        color T = color U → ∀ e ∈ G.edgeSet, (∀ x ∈ e, x ∈ T) → ¬ (∀ x ∈ e, x ∈ U)) →
    (∀ e ∈ G.edgeSet, {T : Finset V | G.IsNClique 3 T ∧ (∀ x ∈ e, x ∈ T)}.ncard ≤ 4) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → 10 < Fintype.card V → 2 ≤ trianglePackingNumber G →
    3 * trianglePackingNumber G < {T : Finset V | G.IsNClique 3 T}.ncard →
    (¬ ∃ color : Finset V → Fin 4,
      ∀ T U : Finset V, G.IsNClique 3 T → G.IsNClique 3 U → T ≠ U →
        color T = color U → ∀ e ∈ G.edgeSet, (∀ x ∈ e, x ∈ T) → ¬ (∀ x ∈ e, x ∈ U)) →
    (∀ e ∈ G.edgeSet, {T : Finset V | G.IsNClique 3 T ∧ (∀ x ∈ e, x ∈ T)}.ncard ≤ 4) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 →
    OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R2_H1_R1_H2_R1
