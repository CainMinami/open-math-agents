import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1_H1_R1

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R2.H2.R1.H1.R1.H2.R1 of step LinearArboricityConjecture.linear_arboricity_conjecture.R2.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1_H1_R1_H2_R1

open LinearArboricityConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ), Nonempty W → 10 < Fintype.card W → (∀ w, (H.neighborSet w).ncard = 2 * k + 1) →
      HasLinearForestDecomposition H (k + 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ), ¬ Nonempty W → 10 < Fintype.card W → (∀ w, (H.neighborSet w).ncard = 2 * k + 1) →
      HasLinearForestDecomposition H (k + 1)

theorem main : H1 → H2 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro W _inst1 H _inst3 k
  by_cases hc : Nonempty W
  · exact @h1 W _inst1 H _inst3 k hc
  · exact @h2 W _inst1 H _inst3 k hc

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1_H1_R1_H2_R1
