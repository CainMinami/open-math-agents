import OMAReductions.R_Green59_green_59_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at j = 606.
-/

namespace OMA.R_Green59_green_59_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ j : ℕ, 303 < j → j ≤ 606 → ∀ᶠ y : ℕ in Filter.atTop,
    ∀ n : ℕ, 2 ≤ n → n < (y+1)^j →
      (∀ p ∈ n.primeFactors, y < p) →
      800*n^2 > y^5 →
      n.primeFactorsList.length < j →
      ∃ l r : List ℕ, l.prod + r.prod = n ∧
        l.length ≤ 2*j-1 ∧ r.length ≤ 2*j-1 ∧
        (∀ a ∈ l, 0 < a ∧ a ≤ y) ∧
        (∀ a ∈ r, 0 < a ∧ a ≤ y)

def H2 : Prop :=
  ∀ j : ℕ, 606 < j → ∀ᶠ y : ℕ in Filter.atTop,
    ∀ n : ℕ, 2 ≤ n → n < (y+1)^j →
      (∀ p ∈ n.primeFactors, y < p) →
      800*n^2 > y^5 →
      n.primeFactorsList.length < j →
      ∃ l r : List ℕ, l.prod + r.prod = n ∧
        l.length ≤ 2*j-1 ∧ r.length ≤ 2*j-1 ∧
        (∀ a ∈ l, 0 < a ∧ a ≤ y) ∧
        (∀ a ∈ r, 0 < a ∧ a ≤ y)

theorem main : H1 → H2 → OMA.R_Green59_green_59_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 606
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_Green59_green_59_R1_H2_R1_H2_R1_H2_R1_H2_R1
