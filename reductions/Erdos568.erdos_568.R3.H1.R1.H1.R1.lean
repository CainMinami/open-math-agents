import OMAReductions.R_Erdos568_erdos_568_R3_H1_R1

-- Reduction Erdos568.erdos_568.R3.H1.R1.H1.R1 of step Erdos568.erdos_568.R3.H1.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos568_erdos_568_R3_H1_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → Fintype.card V ≤ 10 → (∃ c > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ c * (n : ℝ) ^ 2) →
    ∀ a : ℕ, ∃ c : ℕ, ∀ (p : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card U + ∑ x, H.degree x ≤ p →
      (∀ S : Finset U, S.Nonempty → ∃ x ∈ S,
        Fintype.card U * (S.filter (H.Adj x)).card ≤ a * p) →
      c * p ≤ Fintype.card W → ¬ G.IsContained R → H.IsContained Rᶜ

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → Fintype.card V ≤ 10 → (∃ c > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ c * (n : ℝ) ^ 2) →
    ∀ a : ℕ, ∃ c : ℕ, ∀ (p : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card U + ∑ x, H.degree x ≤ p →
      (∀ S : Finset U, S.Nonempty → ∃ x ∈ S,
        Fintype.card U * (S.filter (H.Adj x)).card ≤ a * p) →
      c * p ≤ Fintype.card W → ¬ G.IsContained R → H.IsContained Rᶜ

theorem main : H1 → H2 →
    OMA.R_Erdos568_erdos_568_R3_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos568_erdos_568_R3_H1_R1_H1_R1
