import OMAReductions.R_mo_74932_R2_H2_R1_H2_R1

/-!
Refine H2 at k = 1018.
-/

namespace OMA.R_mo_74932_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 509 < k → k ≤ 1018 → ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ E : Finset ℕ,
    (∀ m ∈ E, 0 < m ∧ m < 2^(k+1) ∧ m % 5 = d ∧
      ¬ ∃ w x y : Fin 4 → ℤ,
        (m : ℤ) = (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4)) →
    E.card < 2^(175*k/256-18)

def H2 : Prop :=
  ∀ k : ℕ, 1018 < k → ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ E : Finset ℕ,
    (∀ m ∈ E, 0 < m ∧ m < 2^(k+1) ∧ m % 5 = d ∧
      ¬ ∃ w x y : Fin 4 → ℤ,
        (m : ℤ) = (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4)) →
    E.card < 2^(175*k/256-18)

theorem main : H1 → H2 → OMA.R_mo_74932_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1018
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mo_74932_R2_H2_R1_H2_R1_H2_R1
