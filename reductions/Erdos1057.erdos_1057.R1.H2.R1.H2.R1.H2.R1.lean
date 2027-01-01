import OMAReductions.R_Erdos1057_erdos_1057_R1_H2_R1_H2_R1

/-!
Refine H2 at K = 606.
-/

namespace OMA.R_Erdos1057_erdos_1057_R1_H2_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ K : ℕ, 303 < K → K ≤ 606 → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    2 ^ (m * (K - 1)) ≤ (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K

def H2 : Prop :=
  ∀ K : ℕ, 606 < K → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    2 ^ (m * (K - 1)) ≤ (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 606
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_Erdos1057_erdos_1057_R1_H2_R1_H2_R1_H2_R1
