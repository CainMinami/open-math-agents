-- corrects: oeis-a350000
import Mathlib

/-!
# Mitosis of a regular polygon (OEIS A350000)

Source: OEIS A350000, "T(n,k) (n >= 3, k >= 0) is the number of cells in a regular n-gon after k
generations of mitosis": "We start at generation 0 with a regular n-gon with a single cell. At each
stage the mitosis process splits each cell into smaller cells by drawing chords between every pair
of points on the boundary of that cell." "Conjecture 1: For a fixed value of n, there are integers r
and s, which are small compared to n, such that T(n,k) is a polynomial in k of degree r for all k >=
s." "Conjecture 2: Apart from the central n-gon when n is odd, any cell will eventually split into a
mixture of triangles and pentagons."

**What was wrong.** (1) The points were the common points of two different segments. From generation
2 on, new chords lie on old segments, so whole segments became points and no cell had sides; the
earlier statement was refuted by this. (2) Conjecture 2 asked for one generation after which all
cells except the central one are triangles or pentagons. But for odd n the central n-gon makes new
cells in every generation, for n = 7 also seven quadrilaterals.

**What changed.** The cells are defined directly. A cell is an open convex polygon; it is cut along
the segments between its corners, and the new cells are the connected components of what is left.
Conjecture 2 is stated for each cell: after some number of generations all the cells that it has
become are triangles or pentagons.

Notes.
* The points on the boundary of a cell are its corners. A point made in the inside of a cell is a
  crossing of two chords that both go on, so it is a corner of every cell around it and never lies
  inside a side of a cell.
* The corners are the extreme points of the closure, so a triangle has 3 and a pentagon has 5. A
  triangle does not change any more; a pentagon becomes ten triangles and a pentagon.
* The cell that contains the centre 0 is the central n-gon when n is odd. For even n no cell of
  generation k ≥ 1 contains 0, and conjecture 2 is then claimed for all cells.
* "small compared to n" is not precise and is not part of the statement. The degree r is the degree
  of the polynomial P.
* Checked by computer: this rule gives the values of T(n,k) in the entry for 5 <= n <= 12 and the
  first generations, and conjecture 2 holds for 4 <= n <= 35 and n = 37, 39 (floating point).
-/

namespace OMA.S_oeis_a350000_c2

/-- The vertices of the regular `n`-gon on the unit circle. -/
def vertices (n : ℕ) : Set ℂ :=
  {z | ∃ j : ℕ, j < n ∧ z = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ))}

/-- The corners of an open convex polygon `R`. -/
def corners (R : Set ℂ) : Set ℂ := Set.extremePoints ℝ (closure R)

/-- The part of the cell `R` that is not on a segment between two corners of `R`. -/
def cut (R : Set ℂ) : Set ℂ :=
  R \ {z | ∃ p ∈ corners R, ∃ q ∈ corners R, z ∈ segment ℝ p q}

/-- One generation of mitosis for a set of cells: every cell is replaced by the connected
components of its part outside the chords. -/
def mitosis (A : Set (Set ℂ)) : Set (Set ℂ) :=
  {S | ∃ R ∈ A, ∃ z ∈ cut R, S = connectedComponentIn (cut R) z}

/-- The cells of the regular `n`-gon after `k` generations. -/
def cells (n k : ℕ) : Set (Set ℂ) :=
  mitosis^[k] {interior (convexHull ℝ (vertices n))}

/-- `T(n,k)`, the number of cells after `k` generations. -/
noncomputable def T (n k : ℕ) : ℕ := (cells n k).ncard

/-- Conjectures 1 and 2 of A350000. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → ∃ (P : Polynomial ℚ) (s : ℕ), ∀ k : ℕ, s ≤ k →
      (T n k : ℚ) = Polynomial.eval (k : ℚ) P) ∧
    ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, ∀ R ∈ cells n k, (Odd n → (0 : ℂ) ∉ R) →
      ∃ m : ℕ, ∀ S ∈ mitosis^[m] {R}, (corners S).ncard = 3 ∨ (corners S).ncard = 5 := by
  sorry

end OMA.S_oeis_a350000_c2
