-- corrects: oeis-a289036
import Mathlib

/-!
OEIS A289036 and A289035, Clark Kimberling, https://oeis.org/A289036.
We encode the fixed point by the one-based ends of its replacement blocks.
The seed 00 gives 0010. Every block starts and ends in zero and contains
exactly one 1, at its penultimate position. Thus there is no 11, and
the input splits into disjoint pairs. Each 00 contributes four letters,
each 01 or 10 three. The first m pairs therefore produce 4m letters minus
the number of ones in the first 2m letters of the fixed point. This count
is the last j with endPos j ≤ 2m+1 (zero if none). Only j < m can occur
since blocks have length at least three and the first has length four.
Conversely these endpoints specify every block (0010 or 010).

The j-th one has endPos j - j - 1 zeros before it. Hence it precedes
zero n exactly when endPos j ≤ n+j, and j ≤ n suffices for the search.
The published strict upper bound has two equality cases.
-/

namespace OMA.S_oeis_a289036_c2
open Filter Topology

def endPos (m : ℕ) : ℕ :=
  4*m - Nat.findGreatest (fun j => (if _h : j < m then
    decide (endPos j ≤ 2*m+1) else false) = true) m
termination_by m

def a (n : ℕ) : ℕ :=
  n + Nat.findGreatest (fun j => endPos j ≤ n+j) n

theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (Real.sqrt 2)) ∧
    a 1 = 1 ∧ a 2 = 2 ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < Real.sqrt 2 - (a n : ℝ) / n ∧
      (Real.sqrt 2 - (a n : ℝ) / n < -1 + Real.sqrt 2 ↔ 3 ≤ n) := by sorry

end OMA.S_oeis_a289036_c2
