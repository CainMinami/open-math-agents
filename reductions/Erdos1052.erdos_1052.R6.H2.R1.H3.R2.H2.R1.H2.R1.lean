import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2_H2_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    n.factorization 3 = b → n.factorization 5 ≤ L

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    n.factorization 3 = b → n.factorization 5 ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 b
  by_cases h : b ≤ 300
  · exact h1 b h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2_H2_R1_H2_R1
