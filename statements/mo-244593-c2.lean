-- corrects: mo-244593
import Mathlib

/-!
Random polyominoes containing 2×2 squares, https://mathoverflow.net/questions/244593
Credit: @pankajarm
`main` proves a perimeter bound for the number of `2×2` squares in a polyomino with `n` cells:
`2 · squares + perimeter ≤ 2 n + 2`, with equality for the rectangles `[0,a) × [0,b)`. Averaging, the expected number of `2×2` squares
of a uniformly random fixed `n`-omino is at most `n + 1 - E[perimeter] / 2`, and the same holds for the uniform
distribution on any nonempty subfamily, for example the `n`-ominoes without holes. Fixed polyominoes are counted up to
translation, by the representatives in `[0,n)²` that touch both axes.
This is a partial answer: it is only an upper bound for the expectation. The exact expectation, its asymptotics in
`n`, a lower bound, and the comparison with polyominoes without holes are not covered.
-/

open Finset

namespace OMA.S_mo_244593_c2

/-- Cells of the square lattice. -/
abbrev Cell : Type := ℤ × ℤ

/-- The four cells sharing an edge with `c`. -/
def nbrs (c : Cell) : Finset Cell := {(c.1 + 1, c.2), (c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1)}

/-- The adjacency graph of the square lattice. -/
def grid : SimpleGraph Cell := SimpleGraph.fromRel fun c d => d ∈ nbrs c

/-- A polyomino: a finite edge-connected set of cells. -/
def IsPolyomino (A : Finset Cell) : Prop := (grid.induce (A : Set Cell)).Connected

/-- The number of `2×2` squares contained in `A`, counted by their lower left cell. -/
def squares (A : Finset Cell) : ℕ :=
  #{c ∈ A | (c.1 + 1, c.2) ∈ A ∧ (c.1, c.2 + 1) ∈ A ∧ (c.1 + 1, c.2 + 1) ∈ A}

/-- The perimeter: the number of pairs of a cell of `A` and a neighbour outside `A`. -/
def perimeter (A : Finset Cell) : ℕ := ∑ c ∈ A, #{d ∈ nbrs c | d ∉ A}

open Classical in
/-- The fixed `n`-ominoes, one representative for each translation class. -/
noncomputable def fixed (n : ℕ) : Finset (Finset Cell) :=
  {A ∈ (Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n).powersetCard n | IsPolyomino A ∧ (∃ c ∈ A, c.1 = 0) ∧ ∃ c ∈ A, c.2 = 0}

/-- The expectation of `X` for the uniform distribution on `F`. -/
def mean (F : Finset (Finset Cell)) (X : Finset Cell → ℕ) : ℚ := (∑ A ∈ F, (X A : ℚ)) / #F

theorem main :
    (∀ A, IsPolyomino A → 2 * squares A + perimeter A ≤ 2 * #A + 2) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ A, A = Ico (0 : ℤ) a ×ˢ Ico (0 : ℤ) b →
      2 * squares A + perimeter A = 2 * #A + 2) ∧
    (∀ n, 1 ≤ n → (fixed n).Nonempty ∧
      ∀ F ⊆ fixed n, F.Nonempty → mean F squares ≤ n + 1 - mean F perimeter / 2) := by sorry

end OMA.S_mo_244593_c2
