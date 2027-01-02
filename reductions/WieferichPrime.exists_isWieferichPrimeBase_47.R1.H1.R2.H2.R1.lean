import OMAReductions.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R2

/-!
Refine H2 at y = 11.
-/

namespace OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ y : ℕ, 1 < y → y ≤ 11 → Odd y → Squarefree (y^2+1) → Squarefree (y^4+y^2+1) →
    ∃ n d : ℕ, d^2 ∣ (∑ i ∈ range n, (y^2)^i) ∧ ¬ d ∣ n

variable {a n p x m : ℕ}

def H2 : Prop :=
  ∀ y : ℕ, 11 < y → Odd y → Squarefree (y^2+1) → Squarefree (y^4+y^2+1) →
    ∃ n d : ℕ, d^2 ∣ (∑ i ∈ range n, (y^2)^i) ∧ ¬ d ∣ n

variable {a n p x m : ℕ}

theorem main : H1 → H2 → OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R2.H2 := by
  intro h1 h2 y hlo
  by_cases h : y ≤ 11
  · exact h1 y hlo h
  · exact h2 y (Nat.lt_of_not_ge h)

end OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R2_H2_R1
