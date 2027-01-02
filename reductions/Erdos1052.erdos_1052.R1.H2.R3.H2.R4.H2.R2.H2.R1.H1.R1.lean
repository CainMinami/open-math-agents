import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1

/-!
Split H1 at b = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (∀ r ∈ n.primeFactors,
      ((n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r).card ≤ b) →
    ∀ (s : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ s, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 ∧
        f p ∈ n.primeFactors ∧ f p ≠ 2 ∧ n.factorization (f p) = 1 ∧ f p ∣ 1+p) →
      Set.InjOn f (s : Set ℕ) → Disjoint s (s.image f) → s.card ≤ C

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (∀ r ∈ n.primeFactors,
      ((n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r).card ≤ b) →
    ∀ (s : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ s, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 ∧
        f p ∈ n.primeFactors ∧ f p ≠ 2 ∧ n.factorization (f p) = 1 ∧ f p ∣ 1+p) →
      Set.InjOn f (s : Set ℕ) → Disjoint s (s.image f) → s.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1.H1 := by
  intro h1 h2 b
  by_cases h : b ≤ 300
  · exact h1 b h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1_H1_R1
