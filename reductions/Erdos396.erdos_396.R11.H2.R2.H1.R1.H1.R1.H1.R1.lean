import OMAReductions.R_Erdos396_erdos_396_R11_H2_R2_H1_R1_H1_R1

/-!
Split H1 at L = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R11_H2_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 300 → ∃ D : ℕ, ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    N < D * ((Finset.range N).filter (fun a => L < a ∧
      ∀ i ∈ Finset.range (L + 1), ∀ p ∈ (a + i).primeFactors,
        p ∣ (a + i).centralBinom)).card

def H2 : Prop :=
  ∀ L : ℕ, 300 < L → ∃ D : ℕ, ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    N < D * ((Finset.range N).filter (fun a => L < a ∧
      ∀ i ∈ Finset.range (L + 1), ∀ p ∈ (a + i).primeFactors,
        p ∣ (a + i).centralBinom)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R11_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 L
  by_cases h : L ≤ 300
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R11_H2_R2_H1_R1_H1_R1_H1_R1
