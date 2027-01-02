import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    20 ≤ padicValNat 2 n →
    ∀ U : Finset ℕ, U ⊆ S → U.card = 7 → 1/12500 < ∑ p ∈ S \ U, 1/(p:ℚ)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    20 ≤ padicValNat 2 n →
    ∀ U : Finset ℕ, U ⊆ S → U.card = 7 → 1/12500 < ∑ p ∈ S \ U, 1/(p:ℚ)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1_H1_R1_H2_R1
