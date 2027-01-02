import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1

/-!
Refine H2 at K₁ = 600.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ K₁ : ℕ, 300 < K₁ → K₁ ≤ 600 → ∃ D : ℕ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < D ∧ ∀ N : ℕ, ∃ X ≥ N,
    X ≤ D * ((range X).filter (fun n => k < n ∧ ∀ i ∈ range (k + 1),
      (n - i).primeFactors ⊆ (Nat.centralBinom (n - i)).primeFactors)).card

def H2 : Prop :=
  ∀ K₁ : ℕ, 600 < K₁ → ∃ D : ℕ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < D ∧ ∀ N : ℕ, ∃ X ≥ N,
    X ≤ D * ((range X).filter (fun n => k < n ∧ ∀ i ∈ range (k + 1),
      (n - i).primeFactors ⊆ (Nat.centralBinom (n - i)).primeFactors)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1.H2 := by
  intro h1 h2 K₁ hlo
  by_cases h : K₁ ≤ 600
  · exact h1 K₁ hlo h
  · exact h2 K₁ (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1
