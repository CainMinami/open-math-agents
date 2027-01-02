-- corrects: oeis-a165373
import Mathlib

/-!
OEIS A165373 (R. H. Hardin, formulas of Colin Barker)
https://oeis.org/A165373

Use zero-based cells (i, i+j), 0 ≤ i < n, 0 ≤ j < 4. Store the array by
diagonals d = 2i+j, in increasing order. A diagonal has two slots, inner
and outer. At d = 2k these are (k-1,k+1) and (k,k). At d = 2k+1 they are
(k,k+1) and (k-1,k+2). A slot outside the strip is padded by 0.

Unit horizontal and vertical edges run between consecutive diagonals.
From the coordinates, the three possible pairs are inner-inner,
inner-outer and outer-inner, whenever both cells exist. Thus a cut of
one colour is exactly a marking of its cells by two sides with both
sides used and none of these three types of edges crossing the cut.
-/

namespace OMA.S_oeis_a165373_c2

abbrev Layer := ℕ × ℕ
abbrev Board := List Layer

def colors : List ℕ := [1, 2, 3, 4]

def free : List Layer := colors.product colors
def pinned (v : ℕ) : List Layer := colors.product [v]

/-- Choices at each diagonal. The corners occupy outer slots on diagonals
0, 3, 2n-2 and 2n+1. For n = 2 the middle two occur in the opposite order.
For n < 2 the distinct corner requirements have no realization. -/
def diagonals : ℕ → List (List Layer)
  | 0 | 1 => [[]]
  | 2 => [[(0,1)], pinned 0, pinned 3, pinned 2, pinned 0, [(0,4)]]
  | k+3 => [[(0,1)], pinned 0, free, pinned 2] ++ List.replicate (2*k) free ++
      [pinned 3, free, pinned 0, [(0,4)]]

/-- Cartesian product of the choices, listing every corner-prescribed array once. -/
def boards : List (List Layer) → List Board
  | [] => [[]]
  | p :: ps => p.flatMap fun t => (boards ps).map (t :: ·)

abbrev Mark := Option Bool
abbrev Painting := Mark × Mark

def footprint (p : Painting) : Bool × Bool := (p.1.isSome, p.2.isSome)
def cells (c : ℕ) (t : Layer) : Bool × Bool := (t.1 == c, t.2 == c)

def compatible (x y : Mark) : Bool := x.isNone || y.isNone || x == y

def intact (p q : Painting) : Bool :=
  compatible p.1 q.1 && compatible p.1 q.2 && compatible p.2 q.1

def usesSide (b : Bool) (p : Painting) : Bool :=
  p.1 == some b || p.2 == some b

/-- Read the marked diagonals from the bottom right back to the top left.
Here none means the cell is absent or belongs to a different colour. -/
def HasCut (c : ℕ) (a : Board) : Prop :=
  ∃ m : List Painting, m.map footprint = a.reverse.map (cells c) ∧
    m.IsChain (fun p q => intact p q = true) ∧
    m.any (usesSide false) = true ∧ m.any (usesSide true) = true

def Connected (a : Board) : Prop :=
  ¬ HasCut 1 a ∧ ¬ HasCut 2 a ∧ ¬ HasCut 3 a ∧ ¬ HasCut 4 a

open scoped Classical in
noncomputable def a (n : ℕ) : ℕ :=
  ((boards (diagonals n)).map fun b => if Connected b then 1 else 0).sum

theorem main :
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => (a n : ℚ)) * (1-X)^5 =
       X^2 * (37 + 120*X + 254*X^2 + 204*X^3 - 171*X^4 + 68*X^5)) ∧
    (∀ n : ℕ, 2 < n → (a n : ℚ) =
      (1107 - 1060*(n:ℚ) + 716*(n:ℚ)^2 - 320*(n:ℚ)^3 + 64*(n:ℚ)^4)/3) ∧
    (∀ n : ℕ, 8 ≤ n → (a n : ℚ) = 5*a (n-1) - 10*a (n-2) + 10*a (n-3) - 5*a (n-4) + a (n-5)) := by
  sorry

end OMA.S_oeis_a165373_c2
