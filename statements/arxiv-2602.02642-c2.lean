-- corrects: arxiv-2602.02642
import Mathlib

/-!
A trefoil grid diagram with a unique grid state of maximal Alexander grading,
https://arxiv.org/abs/2602.02642
Credit: @pankajarm

Construction for one fibered knot; the question for all fibered knots is not covered. A grid
diagram of size n is a pair of permutations O, X of Fin n with O i ≠ X i (column i has its O in
row O i and its X in row X i); a grid state is a permutation s (the point of column i is in row
s i). Coordinates are doubled, so lattice points are even and markings odd. The Alexander grading
is the one of Ozsváth–Stipsicz–Szabó (Grid Homology for Knots and Links), A = (M_O - M_X)/2 - (n-1)/2,
and `alex4` is 4A. main: for the 5 × 5 diagram O = id, X i = i + 2 (mod 5), which has one
component, the state s = X is the only state of maximal grading, with A = 1. That this diagram
is a trefoil is not proved here (a Python check of its graded Euler characteristic gives the
Alexander polynomial t - 1 + t⁻¹). The question is due to the source (Ghiggini–Ni background).
-/

namespace OMA.S_arxiv_2602_02642_c2

/-- The number of pairs (p, q) in P × Q with p strictly south-west of q. -/
def I (P Q : Finset (ℤ × ℤ)) : ℤ :=
  (((P ×ˢ Q).filter fun pq => pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2).card : ℤ)

/-- Twice the symmetrized count J(P, Q). -/
def twoJ (P Q : Finset (ℤ × ℤ)) : ℤ := I P Q + I Q P

/-- The lattice points of a grid state, in doubled coordinates. -/
def statePoints {n : ℕ} (s : Equiv.Perm (Fin n)) : Finset (ℤ × ℤ) :=
  Finset.univ.image fun i : Fin n => (2 * (i : ℤ), 2 * ((s i : ℕ) : ℤ))

/-- The markings of one kind, at the centres of their squares, in doubled coordinates. -/
def markPoints {n : ℕ} (m : Equiv.Perm (Fin n)) : Finset (ℤ × ℤ) :=
  Finset.univ.image fun i : Fin n => (2 * (i : ℤ) + 1, 2 * ((m i : ℕ) : ℤ) + 1)

/-- Twice the Maslov grading M_m(s) = J(s, s) - 2 J(s, m) + J(m, m) + 1. -/
def twoM {n : ℕ} (m s : Equiv.Perm (Fin n)) : ℤ :=
  twoJ (statePoints s) (statePoints s) - 2 * twoJ (statePoints s) (markPoints m) +
    twoJ (markPoints m) (markPoints m) + 2

/-- Four times the Alexander grading A(s) = (M_O(s) - M_X(s))/2 - (n - 1)/2. -/
def alex4 {n : ℕ} (O X s : Equiv.Perm (Fin n)) : ℤ :=
  twoM O s - twoM X s - 2 * ((n : ℤ) - 1)

theorem main :
    (∀ i : Fin 5, (1 : Equiv.Perm (Fin 5)) i ≠ (finRotate 5 ^ 2) i) ∧
    (∀ k : ℕ, 0 < k → k < 5 → ∀ i : Fin 5, ((finRotate 5 ^ 2) ^ k) i ≠ i) ∧
    alex4 1 (finRotate 5 ^ 2) (finRotate 5 ^ 2) = 4 ∧
    ∀ s : Equiv.Perm (Fin 5), s ≠ finRotate 5 ^ 2 →
      alex4 1 (finRotate 5 ^ 2) s < alex4 1 (finRotate 5 ^ 2) (finRotate 5 ^ 2) := by
  sorry

end OMA.S_arxiv_2602_02642_c2
