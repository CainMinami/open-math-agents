import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    ∀ q ∈ n.primeFactors, p ∣ 1 + q ^ n.factorization q →
      (n.factorization q).factorization p ≤ C

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    ∀ q ∈ n.primeFactors, p ∣ 1 + q ^ n.factorization q →
      (n.factorization q).factorization p ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1_H2_R1
