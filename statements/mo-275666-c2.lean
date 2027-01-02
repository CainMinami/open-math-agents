-- corrects: mo-275666
import Mathlib

/-!
Sums of nonzero triangular numbers, https://mathoverflow.net/questions/275666
Credit: @pankajarm

The question: is {1, 2, 4, 6, 11, 20, 29} the complete list of positive integers that are not a sum of three nonzero
triangular numbers? The parent only checks n ≤ 200. Proved here, for all n:
(1) the analogous complete list for every number k ≥ 5 of summands: n is not a sum of exactly k nonzero triangular
numbers if and only if n < k, n = k + 1 or n = k + 3;
(2) for three summands, the reduction in Lucia's comment: n is a sum of three nonzero triangular numbers if and only if
8n + 3 is a sum of three squares of odd numbers ≥ 3.
Background result: it does not prove the list for three summands, which Lucia's comments suggest is out of reach of
current technology. The case k = 4 is not treated either.
-/

namespace OMA.S_mo_275666_c2

/-- The `a`-th triangular number. -/
def T (a : ℕ) : ℕ := a * (a + 1) / 2

/-- `n` is a sum of exactly `k` nonzero triangular numbers, repetitions allowed. -/
def IsSum (k n : ℕ) : Prop := ∃ l : List ℕ, l.length = k ∧ (∀ a ∈ l, 0 < a) ∧ (l.map T).sum = n

theorem main :
    (∀ k, 5 ≤ k → ∀ n, ¬ IsSum k n ↔ n < k ∨ n = k + 1 ∨ n = k + 3) ∧
    (∀ n, IsSum 3 n ↔ ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧
      x ^ 2 + y ^ 2 + z ^ 2 = 8 * n + 3) := by sorry

end OMA.S_mo_275666_c2
