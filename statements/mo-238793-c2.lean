-- corrects: mo-238793
import Mathlib

/-!
Complexity of integer programming with added predicates, https://mathoverflow.net/questions/238793
Credit: @pankajarm
This settles the question's displayed example completely; it is a partial answer, since the general
complexity question (polynomial time for fixed dimension with a Fibonacci or power-of-2 predicate) is not
covered. `System x₁ x₂ k` is the example with the power-of-2 condition written as `2x₁ + 5x₂ = 2^k`.
Part 1: every integer solution has `k ≤ 9`, `1 ≤ x₁ ≤ 453` and `-181 ≤ x₂ ≤ 12`, so the example
reduces to a finite search (the two linear constraints already bound `2x₁ + 5x₂ ≤ 736`). Part 2: with positive variables,
as allowed in the comments, there are exactly ten solutions, listed explicitly.
-/

namespace OMA.S_mo_238793_c2

def System (x₁ x₂ : ℤ) (k : ℕ) : Prop :=
  3 * x₁ + 2 * x₂ ≤ 1000 ∧ 17 * x₂ - x₁ ≤ 5 ∧ 2 * x₁ + 5 * x₂ = 2 ^ k

theorem main :
    (∀ (x₁ x₂ : ℤ) (k : ℕ), System x₁ x₂ k →
      k ≤ 9 ∧ 1 ≤ x₁ ∧ x₁ ≤ 453 ∧ -181 ≤ x₂ ∧ x₂ ≤ 12) ∧
    (∀ (x₁ x₂ : ℤ) (k : ℕ), 0 < x₁ → 0 < x₂ →
      (System x₁ x₂ k ↔ (x₁, x₂, k) ∈
        [(59, 2, 7), (113, 6, 8), (118, 4, 8), (123, 2, 8), (226, 12, 9),
         (231, 10, 9), (236, 8, 9), (241, 6, 9), (246, 4, 9), (251, 2, 9)])) := by sorry

end OMA.S_mo_238793_c2
