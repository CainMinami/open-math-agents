-- corrects: arxiv-2307.00440
import Mathlib

/-!
# Which dissections of a polygon into triangles and quadrilaterals give unitary friezes

Source: https://arxiv.org/abs/2307.00440 (version 2), Section 3, Conjecture 1: "Let D be a
dissection of a polygon into triangles and quadrilaterals. Then, the frieze f_D is unitary if and
only if D can be decomposed into a set of towers."

**What was wrong.** The statement was Lemmas 2 and 3 and Corollary 1 of the source, which compute
the weights of the arcs in one tower. Conjecture 1 was not stated.

**What changed.** Conjecture 1 is stated in full, for all polygons with at least 3 sides.

Notes.
* The polygon has the vertices 0, ..., N − 1 in this order. A dissection is a set D of pairwise
  non-crossing diagonals (i, j), i < j. With t triangles and q quadrilaterals among its pieces, all
  pieces are of these two kinds if and only if t + 2 q = N − 2.
* The frieze f_D (Section 2.2 of the source) has its values in ℤ[√2], with weight 1 on the sides and
  on the arcs of D, and weight √2 on the two diagonals of each quadrilateral. The Ptolemy relation
  at the crossings with the arcs of D then gives the other weights, so f_D exists and is unique.
  Only the values f i j with i < j are used.
* f_D is unitary if some triangulation of the polygon has only arcs with unit weight (Definition 3).
  A triangulation is a set of N − 3 pairwise non-crossing diagonals.
* An n-tower (Definition 5) is a triangle with a straight row of n quadrilaterals on one of its
  sides, n ≥ 0. Here r is the roof point, and u 0, ..., u n and v 0, ..., v n are the two sides of
  the row. A decomposition into towers is a partition of the set of the pieces into towers.
* The source proves that a decomposition into towers gives a unitary frieze (Theorem 1), and the
  converse if every vertex lies in at most three pieces (Corollary 2). The converse in general is
  open.
* Numerical check: the conjecture is true for all the 76000 dissections with N ≤ 11; for N = 11,
  52261 of the 59345 dissections are unitary.
-/

namespace OMA.S_arxiv_2307_00440_c2

/-- The pair (i, j) with i < j is a diagonal of the polygon with vertices 0, ..., N − 1. -/
def IsDiagonal (N : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 + 1 < e.2 ∧ e.2 < N ∧ ¬ (e.1 = 0 ∧ e.2 + 1 = N)

/-- A set of pairwise non-crossing diagonals. -/
def IsNoncrossing (N : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ D, IsDiagonal N e) ∧
    ∀ e ∈ D, ∀ e' ∈ D, ¬ (e.1 < e'.1 ∧ e'.1 < e.2 ∧ e.2 < e'.2)

/-- For i < j, the vertices i and j are joined by a side of the polygon or by an arc of D. -/
def Joined (N : ℕ) (D : Finset (ℕ × ℕ)) (i j : ℕ) : Prop :=
  i < j ∧ j < N ∧ (j = i + 1 ∨ (i = 0 ∧ j + 1 = N) ∨ (i, j) ∈ D)

/-- The triangle with vertices a < b < c is a piece of the dissection. -/
def IsTriangle (N : ℕ) (D : Finset (ℕ × ℕ)) (a b c : ℕ) : Prop :=
  Joined N D a b ∧ Joined N D b c ∧ Joined N D a c

/-- The quadrilateral with vertices a < b < c < d is a piece of the dissection. -/
def IsQuad (N : ℕ) (D : Finset (ℕ × ℕ)) (a b c d : ℕ) : Prop :=
  Joined N D a b ∧ Joined N D b c ∧ Joined N D c d ∧ Joined N D a d ∧
    (a, c) ∉ D ∧ (b, d) ∉ D

open Classical in
/-- The triangles of the dissection, as sets of vertices. -/
noncomputable def triangles (N : ℕ) (D : Finset (ℕ × ℕ)) : Finset (Finset ℕ) :=
  (Finset.range N).powerset.filter fun S => ∃ a b c, S = {a, b, c} ∧ IsTriangle N D a b c

open Classical in
/-- The quadrilaterals of the dissection, as sets of vertices. -/
noncomputable def quads (N : ℕ) (D : Finset (ℕ × ℕ)) : Finset (Finset ℕ) :=
  (Finset.range N).powerset.filter fun S => ∃ a b c d, S = {a, b, c, d} ∧ IsQuad N D a b c d

/-- D is a dissection of the polygon into triangles and quadrilaterals. -/
def IsDissection (N : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  IsNoncrossing N D ∧ (triangles N D).card + 2 * (quads N D).card + 2 = N

/-- f is the frieze of the dissection D (on the pairs i < j). -/
def IsFriezeOf (N : ℕ) (D : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℤ√2) : Prop :=
  (∀ i j, Joined N D i j → f i j = 1) ∧
  (∀ a b c d, IsQuad N D a b c d → f a c = Zsqrtd.sqrtd ∧ f b d = Zsqrtd.sqrtd) ∧
  ∀ i k j l, i < k → k < j → j < l → l < N →
    f i j * f k l = f i k * f j l + f i l * f k j

/-- Some triangulation of the polygon has only arcs whose weight is a unit of ℤ[√2]. -/
def IsUnitary (N : ℕ) (f : ℕ → ℕ → ℤ√2) : Prop :=
  ∃ T : Finset (ℕ × ℕ), IsNoncrossing N T ∧ T.card + 3 = N ∧ ∀ e ∈ T, IsUnit (f e.1 e.2)

/-- x and y are joined, in one of the two orders. -/
def Adj (N : ℕ) (D : Finset (ℕ × ℕ)) (x y : ℕ) : Prop := Joined N D x y ∨ Joined N D y x

/-- The set S of pieces is a tower: the triangle r, u 0, v 0, and the n different quadrilaterals
u i, u (i+1), v (i+1), v i for i < n. -/
def IsTower (N : ℕ) (D : Finset (ℕ × ℕ)) (S : Finset (Finset ℕ)) : Prop :=
  ∃ (n r : ℕ) (u v : ℕ → ℕ), ({r, u 0, v 0} : Finset ℕ) ∈ triangles N D ∧
    (∀ i < n, ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ) ∈ quads N D ∧
      Adj N D (u i) (u (i + 1)) ∧ Adj N D (v i) (v (i + 1)) ∧
      Adj N D (u i) (v i) ∧ Adj N D (u (i + 1)) (v (i + 1))) ∧
    S = insert ({r, u 0, v 0} : Finset ℕ)
      ((Finset.range n).image fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ)) ∧
    S.card = n + 1

/-- **Conjecture 1.** The frieze of a dissection of a polygon into triangles and quadrilaterals is
unitary if and only if the pieces of the dissection can be partitioned into towers. -/
theorem main : ∀ (N : ℕ) (D : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℤ√2), 3 ≤ N →
    IsDissection N D → IsFriezeOf N D f →
    (IsUnitary N f ↔
      ∃ P : Finpartition (triangles N D ∪ quads N D), ∀ S ∈ P.parts, IsTower N D S) := by
  sorry

end OMA.S_arxiv_2307_00440_c2
