-- corrects: oeis-a096121
import Mathlib

namespace OMA.S_oeis_a096121_c2

/-!
A096121 counts directed rook walks landing on every square exactly once.
A and B are the unvisited columns in the current and opposite rows.
The next landing is in the current row, with its column chosen freely.
After landing at i we either stay in this row for the next choice, or
immediately land in the opposite row at i and exchange the row roles.
In the latter case another vertical step is impossible since both squares
at i have been consumed. Thus the two branches are disjoint, distinguished
by the actual next edge. Empty boards have one empty completion.
Fuel bounds the number of choices, each consuming at least one square.
-/
def walks {n : ℕ} : ℕ → Finset (Fin n) → Finset (Fin n) → ℕ
  | 0, A, B => if A = ∅ ∧ B = ∅ then 1 else 0
  | t+1, A, B =>
    if A = ∅ ∧ B = ∅ then 1 else
    ∑ i ∈ A, (walks t (A.erase i) B +
      if i ∈ B then walks t (B.erase i) (A.erase i) else 0)

def continuant : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => (n+1) * continuant (n+1) + continuant n

/-- The two choices of starting row have equal counts by row reflection. -/
theorem main : ∀ n : ℕ, 0 < n →
    2 * walks (n := n) (2*n) Finset.univ Finset.univ =
      2 * n.factorial * continuant n := by sorry

end OMA.S_oeis_a096121_c2
