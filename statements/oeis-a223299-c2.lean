-- corrects: oeis-a223299
import Mathlib

/-!
# A223299: triangular graph colorings of n X 2 arrays, counted on the arrays

Source: https://oeis.org/A223299 (R. H. Hardin, 2013; Colin Barker, 2018)
Credit: completing edition by @pankajarm (former edition by @thomasfredrickson).

**The entry.** A223299: 4 X 4 X 4 triangular graph coloring a rectangular array: number of n X 2
0..9 arrays where 0..9 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7
4,7 6,7 4,8 5,8 7,8 5,9 8,9 and every array movement to a horizontal or vertical neighbor moves along
an edge of this graph. Data 36, 324, 3132, 30564, ... (offset 1). Barker conjectured the g.f.
36x(1 - 2x)/(1 - 11x + 12x^2) and the closed form with sqrt(73); these are the site question.

**The former edition** (statement by @thomasfredrickson) defines a(n) by a list program:
`grids n r` lists the sequences of rows that start with the oriented edge `r` and continue by
compatible rows, and a(n + 1) is the total length; a(0) = 0 is the constant term of the generating
series. It proves Barker's recurrence, g.f. and closed form for that program. It does not define the
arrays that the entry counts.

**What is stated here.** `Adj x y` says that the vertices `x y : Fin 10` are joined by an edge of the
entry's graph (the edge list `edges`, in either order). An n X 2 array is `A : Fin n → Fin 2 → Fin 10`;
it is admissible when its two horizontally adjacent cells in every row, and every two vertically
adjacent cells in each column, hold adjacent vertices. `count n` is the number of admissible arrays.
`main` says that `count n = a n` for every n ≥ 1 (the entry's offset; for n = 0 the empty array is
the only one, while the former edition sets a(0) = 0 as the constant term of its g.f.), and then
states the former edition's theorem word for word.
-/

namespace OMA.S_oeis_a223299_c2
open PowerSeries

abbrev Row := ℕ × ℕ

def edges : List Row := [
  (0,1), (0,2), (1,2), (1,3), (1,4), (2,4), (3,4), (2,5), (4,5),
  (3,6), (3,7), (4,7), (6,7), (4,8), (5,8), (7,8), (5,9), (8,9)]

def rows : List Row := edges ++ edges.map Prod.swap

def after (r : Row) : List Row :=
  rows.filter fun s => rows.contains (r.1, s.1) && rows.contains (r.2, s.2)

/-- All grids with a fixed first row and exactly n further rows. -/
def grids : ℕ → Row → List (List Row)
  | 0, r => [[r]]
  | n + 1, r => (after r).flatMap fun s => (grids n s).map (r :: ·)

/-- Count all grids of positive height, using zero as the generating-series constant. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => (rows.flatMap (grids n)).length

noncomputable def closedValue (n : ℕ) : ℝ :=
  let s := Real.sqrt 73
  3 / s * ((s - 1) * ((11 - s)/2)^n + (s + 1) * ((11 + s)/2)^n)

/-- `x` and `y` are joined by an edge of the entry's graph. -/
def Adj (x y : Fin 10) : Prop := ((x : ℕ), (y : ℕ)) ∈ edges ∨ ((y : ℕ), (x : ℕ)) ∈ edges

/-- An n X 2 array of vertices in which horizontally and vertically adjacent cells hold adjacent
vertices. -/
def Admissible {n : ℕ} (A : Fin n → Fin 2 → Fin 10) : Prop :=
  (∀ i : Fin n, Adj (A i 0) (A i 1)) ∧
    ∀ (i : Fin n) (j : Fin 2) (h : (i : ℕ) + 1 < n), Adj (A i j) (A ⟨(i : ℕ) + 1, h⟩ j)

/-- A223299(n): the number of admissible n X 2 arrays. -/
noncomputable def count (n : ℕ) : ℕ := Set.ncard {A : Fin n → Fin 2 → Fin 10 | Admissible A}

theorem main :
    (∀ n : ℕ, 1 ≤ n → count n = a n) ∧
    (∀ n : ℕ, a (n+3) + 12 * a (n+1) = 11 * a (n+2)) ∧
    ((1 - 11 * X + 12 * X ^ 2) *
      (PowerSeries.mk (fun n => (a n : ℚ))) = 36 * X * (1 - 2 * X)) ∧
    ∀ n : ℕ, (a (n+1) : ℝ) = closedValue (n+1) := by
  sorry

end OMA.S_oeis_a223299_c2
