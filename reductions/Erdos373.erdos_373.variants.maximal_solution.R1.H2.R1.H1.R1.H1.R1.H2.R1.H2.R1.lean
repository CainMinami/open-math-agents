import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1484.
-/

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 742 < n → n ≤ 1484 → (∀ p : ℕ, p.Prime → p ≤ n → p ≤ n - 3) →
    (∀ p : ℕ, p.Prime → p ∣ n.descFactorial 3 → p.factorial ∣ n.descFactorial 3) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 1484 < n → (∀ p : ℕ, p.Prime → p ≤ n → p ≤ n - 3) →
    (∀ p : ℕ, p.Prime → p ∣ n.descFactorial 3 → p.factorial ∣ n.descFactorial 3) →
    False

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1484
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
