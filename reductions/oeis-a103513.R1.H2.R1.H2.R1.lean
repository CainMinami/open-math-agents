import OMAReductions.R_oeis_a103513_R1_H2_R1

/-!
Refine H2 at k = 22.
-/

namespace OMA.R_oeis_a103513_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 11 < k → k ≤ 22 → (primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 1).Prime ∨
    ∃ n : ℕ, 1 ≤ n ∧ 2 ^ n + 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 ∧
      (∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (k - 1) < q →
        q ^ 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n →
        ¬ q ∣ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n)

def H2 : Prop :=
  ∀ k : ℕ, 22 < k → (primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 1).Prime ∨
    ∃ n : ℕ, 1 ≤ n ∧ 2 ^ n + 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 ∧
      (∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (k - 1) < q →
        q ^ 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n →
        ¬ q ∣ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a103513_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 22
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a103513_R1_H2_R1_H2_R1
