-- corrects: mo-187699
import Mathlib

/-!
# Counting divisor partitions
Source: https://mathoverflow.net/questions/187699

Keep the original number n fixed as the remaining sum changes.
The table entry count n s k counts partitions of s with parts at most k.
At each positive bound we may skip it, or use one copy and retain the
same bound for further copies. Only divisors of n may be used.
-/

namespace OMA.S_mo_187699_c2

def count (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | s + 1, k + 1 =>
    count n (s + 1) k +
      if k + 1 ∣ n ∧ k ≤ s then count n (s - k) (k + 1) else 0
termination_by s k => s + k
decreasing_by all_goals omega

def partitions (n : ℕ) : Set (List ℕ) :=
  {l | l.sum = n ∧ l.Pairwise (· ≥ ·) ∧ ∀ d ∈ l, 0 < d ∧ d ∣ n}

theorem main : ∀ n : ℕ, 0 < n →
    (partitions n).Finite ∧ (partitions n).ncard = count n n n := by sorry

end OMA.S_mo_187699_c2
