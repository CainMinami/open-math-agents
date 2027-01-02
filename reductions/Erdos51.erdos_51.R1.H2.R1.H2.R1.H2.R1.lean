import OMAReductions.R_Erdos51_erdos_51_R1_H2_R1_H2_R1

-- Reduction Erdos51.erdos_51.R1.H2.R1.H2.R1.H2.R1 of step Erdos51.erdos_51.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos51_erdos_51_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Nat

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → Squarefree d →
    ∃ b t : ℕ, Squarefree b ∧ 0 < t ∧ t.primeFactors ⊆ b.primeFactors ∧
      ∀ p ∈ d.primeFactors, ∀ S : Finset ℕ,
        (∀ q ∈ S, Nat.Prime q ∧ p ∣ q - 1) →
        ∀ u : ℕ, t * (∏ q ∈ b.primeFactors, (q - 1)) =
          u * (∏ q ∈ S, (q - 1)) → p ∣ u

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → Squarefree d →
    ∃ b t : ℕ, Squarefree b ∧ 0 < t ∧ t.primeFactors ⊆ b.primeFactors ∧
      ∀ p ∈ d.primeFactors, ∀ S : Finset ℕ,
        (∀ q ∈ S, Nat.Prime q ∧ p ∣ q - 1) →
        ∀ u : ℕ, t * (∏ q ∈ b.primeFactors, (q - 1)) =
          u * (∏ q ∈ S, (q - 1)) → p ∣ u

theorem main : H1 → H2 →
    OMA.R_Erdos51_erdos_51_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_Erdos51_erdos_51_R1_H2_R1_H2_R1_H2_R1
