import OMAReductions.R_oeis_a214852_R1

/-!
Split H1 at M = 300.
-/

namespace OMA.R_oeis_a214852_R1_H1_R1

open OMA.S_oeis_a214852

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 300 → ∃ X : ℕ, M ≤ X ∧
    (X : ℚ) < 3 * ∑ k ∈ Finset.Ico (X ^ 2) (2 * X ^ 2),
      ((1 / 3 : ℚ) ^ ((binaryZeroCount (Nat.fib k) - binaryOneCount (Nat.fib k)) +
        (binaryOneCount (Nat.fib k) - binaryZeroCount (Nat.fib k)))) ^ 2

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → ∃ X : ℕ, M ≤ X ∧
    (X : ℚ) < 3 * ∑ k ∈ Finset.Ico (X ^ 2) (2 * X ^ 2),
      ((1 / 3 : ℚ) ^ ((binaryZeroCount (Nat.fib k) - binaryOneCount (Nat.fib k)) +
        (binaryOneCount (Nat.fib k) - binaryZeroCount (Nat.fib k)))) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a214852_R1.H1 := by
  intro h1 h2 M
  by_cases h : M ≤ 300
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_oeis_a214852_R1_H1_R1
