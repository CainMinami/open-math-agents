import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = 13 →
    n.factorization 3 = 1 ∧ n.factorization 5 = 1 ∧ n.factorization 7 = 1 ∧
      ∃ d ∈ ({13, 19, 31} : Finset ℕ), n.factorization d = 1 ∧
        n.primeFactors.filter (fun p => p ^ n.factorization p < d) = {3, 5, 7}

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = 13 →
    n.factorization 3 = 1 ∧ n.factorization 5 = 1 ∧ n.factorization 7 = 1 ∧
      ∃ d ∈ ({13, 19, 31} : Finset ℕ), n.factorization d = 1 ∧
        n.primeFactors.filter (fun p => p ^ n.factorization p < d) = {3, 5, 7}

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
