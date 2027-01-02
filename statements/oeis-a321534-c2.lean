-- corrects: oeis-a321534
import Mathlib

/-!
OEIS A321534: optimal rook placements up to symmetry, https://oeis.org/A321534
Credit: @Harry-Jing

What the source asks: the entry counts, up to the symmetries of the square, the placements of n non-attacking
rooks on an n X n board whose number of distinct directions is the maximum A321531(n), and it conjectures
a(n) = A321532(n)/8 for n >= 4, where A321532(n) is the number of such placements without identifying symmetric ones.
This edition states the question itself: the conjecture, for every n >= 4, with the three sequences defined as in
their entries. It is a true statement; the entry records a proof by Bennett Sessa (2026),
https://github.com/sessab2/oeis-chess/blob/main/PROOF.md, and the result is his.
What the earlier statement got wrong: it counted rational slopes, whereas A321531 says that directions are determined
up to scaling and up to the dihedral action of the square, so that (1,2), (2,-4) and (2,1) are all the same direction;
with slopes the maxima are different sequences and the claim fails at n = 4.
Nothing is left uncovered: all n >= 4 are included.
Conventions: rows and columns are numbered by Fin n, a placement is a permutation s with the rooks at (i, s i); the
direction of a step with absolute gaps x and y is the pair (smaller gap, larger gap) divided by the gcd of the gaps.
-/

namespace OMA.S_oeis_a321534_c2

/-- The direction of a step with absolute column gap `x` and absolute row gap `y`, up to scaling and up to the
symmetries of the square: the sorted pair of gaps divided by their greatest common divisor. -/
def direction (x y : ℕ) : ℕ × ℕ :=
  (min x y / Nat.gcd x y, max x y / Nat.gcd x y)

/-- The set of distinct directions between two different rooks of the placement `(i, s i)`. -/
def directions {n : ℕ} (s : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin n)).offDiag).image
    (fun p => direction (Nat.dist (p.1 : ℕ) (p.2 : ℕ)) (Nat.dist (s p.1 : ℕ) (s p.2 : ℕ)))

/-- A321531: the maximum number of distinct directions between `n` non-attacking rooks on an `n X n` board. -/
def A321531 (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).sup (fun s => (directions s).card)

/-- The placements that attain the maximum number of distinct directions. -/
def optimal (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun s => (directions s).card = A321531 n)

/-- A321532: the number of placements that attain the maximum number of distinct directions. -/
def A321532 (n : ℕ) : ℕ := (optimal n).card

/-- The images of a placement under the eight symmetries of the square: transpose the board or not (the inverse
permutation), then reverse the rows or not, and reverse the columns or not. -/
def images {n : ℕ} (s : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.univ : Finset (Bool × Bool × Bool)).image (fun t =>
    (if t.2.1 then Fin.revPerm else 1) * (if t.1 then s⁻¹ else s) * (if t.2.2 then Fin.revPerm else 1))

/-- A321534: the number of optimal placements up to the symmetries of the square, that is, the number of different
classes `images s` of optimal placements `s`. -/
def A321534 (n : ℕ) : ℕ := ((optimal n).image images).card

theorem main : ∀ n : ℕ, 4 ≤ n → (A321534 n : ℚ) = (A321532 n : ℚ) / 8 := by sorry

end OMA.S_oeis_a321534_c2
