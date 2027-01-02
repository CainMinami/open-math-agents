-- corrects: oeis-a320497
import Mathlib

/-!
# OEIS A320497, Colin Barker's generating function and recurrence

Use the periodic graph of Rémy Sigrist's PARI program at
https://oeis.org/A320497/a320497.gp.txt in translation coordinates.
A vertex (i,(p,q)) represents motif i translated by p(2,4) + q(-4,6).
The 21 representatives in order, in the program's (real, imaginary) coordinates, are
[(0, -1), (0, 0), (-1, 0), (0, -2), (1, -2), (1, 0), (0, 1), (-2, 1), (-2, 0), (-1, -2), (0, -3), (2, -2), (2, -3), (2, -1), (-1, 2), (-2, 2), (-3, 2), (-3, 0), (-2, -1), (2, 0), (0, 2)].
Thus motif 0 in cell (0,0) is the specified C vertex. To reproduce the edge list,
take the six triangular-lattice steps from each representative, delete hexagon
centers and forbidden edges in both directions as in the program, and express
each endpoint as a representative plus a translation. The second component
of each edge indexes that translation in steps. Both orientations are listed.
-/

namespace OMA.S_oeis_a320497_c2

abbrev Cell := ℤ × ℤ

def steps : List Cell := [(0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

def edges : List (List (ℕ × ℕ)) := [
    [(1, 0), (2, 0), (3, 0), (4, 0)],
    [(5, 0), (6, 0), (2, 0), (0, 0)],
    [(1, 0), (7, 0), (8, 0), (0, 0)],
    [(4, 0), (0, 0), (9, 0), (10, 0)],
    [(11, 0), (0, 0), (3, 0), (12, 0)],
    [(1, 0), (13, 0)],
    [(14, 0), (1, 0)],
    [(15, 0), (16, 0), (8, 0), (2, 0)],
    [(2, 0), (7, 0), (17, 0), (18, 0)],
    [(3, 0), (18, 0)],
    [(3, 0), (16, 5)],
    [(17, 6), (13, 0), (4, 0), (12, 0)],
    [(11, 0), (4, 0), (15, 5), (14, 5)],
    [(19, 0), (5, 0), (11, 0), (17, 6)],
    [(20, 0), (12, 2), (15, 0), (6, 0)],
    [(14, 0), (12, 2), (16, 0), (7, 0)],
    [(15, 0), (10, 2), (19, 3), (7, 0)],
    [(8, 0), (13, 3), (11, 3), (18, 0)],
    [(8, 0), (17, 0), (20, 4), (9, 0)],
    [(16, 6), (13, 0)],
    [(18, 1), (14, 0)]]

def walk : ℕ → ℕ → Cell → Prop
  | 0, i, p => i = 0 ∧ p = 0
  | n+1, i, p => ∃ e ∈ edges.getD i [], walk n e.1 (p + steps.getD e.2 0)

/-- Exact graph distance, with negative levels empty. -/
def sphere (n : ℤ) (i : ℕ) (p : Cell) : Prop :=
  ∃ m : ℕ, (m : ℤ) = n ∧ walk m i p ∧ ∀ j < m, ¬walk j i p

/-- Number of vertices in the distance-n sphere about C. -/
noncomputable def a (n : ℤ) : ℤ :=
  ∑ i ∈ Finset.range 21, ({p : Cell | sphere n i p}.ncard : ℤ)

def numerator : List ℤ :=
  [1,4,8,10,14,16,21,24,24,26,22,26,26,22,22,22,23,22,18,12,8,6,5,2,-2,-4]

/-- Coefficientwise (1-X^6)(1-X^16) ∑ a(n) X^n = P(X), and its tail recurrence. -/
theorem main :
    (∀ n : ℕ, a n - a ((n : ℤ) - 6) - a ((n : ℤ) - 16) + a ((n : ℤ) - 22) = numerator.getD n 0) ∧
    (∀ n : ℕ, 25 < n → a n = a ((n : ℤ) - 6) + a ((n : ℤ) - 16) - a ((n : ℤ) - 22)) := by sorry

end OMA.S_oeis_a320497_c2
