import OMAReductions.R_oeis_a099742_R1_H2_R1

/-!
Refine H2 at n = 2000.
-/

namespace OMA.R_oeis_a099742_R1_H2_R1_H2_R1

open OMA.S_oeis_a099742

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 2000 → ∃ B : ℕ, 0 < B ∧
      let M := (((lesserTwin n : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat
      (M ∈ ({3, 5, 11, 17, 29} : Finset ℕ) ∨
        (30 < M ∧ M % 30 ∈ ({11, 17, 29} : Finset ℕ) ∧
          ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ M + 2 → ¬ q ∣ M ∧ ¬ q ∣ M + 2))

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ B : ℕ, 0 < B ∧
      let M := (((lesserTwin n : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat
      (M ∈ ({3, 5, 11, 17, 29} : Finset ℕ) ∨
        (30 < M ∧ M % 30 ∈ ({11, 17, 29} : Finset ℕ) ∧
          ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ M + 2 → ¬ q ∣ M ∧ ¬ q ∣ M + 2))

theorem main : H1 → H2 → OMA.R_oeis_a099742_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a099742_R1_H2_R1_H2_R1
