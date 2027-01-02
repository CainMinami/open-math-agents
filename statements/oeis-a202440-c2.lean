-- corrects: oeis-a202440
import Mathlib

/-!
# A202440: (n+2) X 3 binary arrays avoiding 001 and 110 in rows, columns and nw-se diagonals, counted on the arrays

Source: https://oeis.org/A202440
Credit: completing edition by @pankajarm (former edition by @ecirak42).

**The entry.** A202440 (offset 1), by R. H. Hardin: Number of (n+2) X 3 binary arrays avoiding
patterns 001 and 110 in rows, columns and nw-to-se diagonals. Data 80, 138, 224, 338, 484, 666,
888, 1154, 1468, ... Formula section:
  Empirical: a(n) = (2/3)*n^3 + 8*n^2 + (100/3)*n + 34 for n>1.
  Conjectures from Colin Barker, May 28 2018:
  G.f.: 2*x*(40 - 91*x + 76*x^2 - 25*x^3 + 2*x^4) / (1 - x)^4.
  a(n) = 4*a(n-1) - 6*a(n-2) + 4*a(n-3) - a(n-4) for n>5.

**What is stated.** An (n+2) X 3 binary array is the list of its n + 2 rows from top to
bottom; a row is a triple (left, middle, right) of booleans, `true` for a one. Three entries
x, y, z read in order avoid the patterns when they are neither 0, 0, 1 nor 1, 1, 0 (`avoids`).
The patterns have length 3, so in a row they are read on the whole row (left to right), in a
column on each three consecutive entries (top to bottom), and on a nw-to-se diagonal on its
three entries: in three columns the only diagonals with three entries are the left entry of a
row, the middle entry of the next row and the right entry of the row after that. `rowOK` is the
row condition and `triple r s t` the condition on three consecutive rows (three columns and the
diagonal); `Triples` asks it of every three consecutive rows. a(n), for n ≥ 1, is the number of
lists of n + 2 rows with every row `rowOK` and `Triples`; a(0) = 0, as in the former edition
(the entry starts at n = 1 and the g.f. has constant coefficient 0). The theorem has two
conjuncts, about this count, as in the former edition: the fourth difference of the terms from
index n + 2 on vanishes (Barker's recurrence for n > 5), and (1 - x)^4 times the g.f. is
2x(40 - 91x + 76x^2 - 25x^3 + 2x^4), coefficient by coefficient (`productCoeff` against
`numerator`).

**Earlier edition.** The former edition (statement by @ecirak42, site PR 8809; proof by
@justusklocke-cloud, PR 10119; later merged proofs by @eltociear, PR 46795, @jeanibarz, PR
52872, and @stefancoburn, PR 130526; confirmation review by @drdedge, issue 340847) defines
a(n) by a transfer count over the 64 states of the last two rows encoded in bits (`count`,
`total`) and proves both conjuncts for it. This edition keeps those conjuncts and states them
for the arrays themselves.

**Earlier work.** No Lean proof of the count over the arrays was found (the site's issues and
pull requests for A202440, the public-repository lists); the former edition's Lean proofs are
about the transfer count. New here is only the Lean proof that the transfer count counts the
arrays.
-/

namespace OMA.S_oeis_a202440_c2

/-- A row of an array with three columns: (left, middle, right), `true` for a one. -/
abbrev Row := Bool × Bool × Bool

/-- Three entries read in order are neither 0, 0, 1 nor 1, 1, 0. -/
def avoids (x y z : Bool) : Prop :=
  ¬ (x = false ∧ y = false ∧ z = true) ∧ ¬ (x = true ∧ y = true ∧ z = false)

/-- The row, read left to right, avoids both patterns. -/
def rowOK (r : Row) : Prop := avoids r.1 r.2.1 r.2.2

/-- Three consecutive rows r, s, t (top to bottom): each column and the nw-to-se diagonal
(left of r, middle of s, right of t) avoid both patterns. -/
def triple (r s t : Row) : Prop :=
  avoids r.1 s.1 t.1 ∧ avoids r.2.1 s.2.1 t.2.1 ∧ avoids r.2.2 s.2.2 t.2.2 ∧
    avoids r.1 s.2.1 t.2.2

/-- Every three consecutive rows satisfy `triple`. -/
def Triples : List Row → Prop
  | r :: s :: t :: w => triple r s t ∧ Triples (s :: t :: w)
  | _ => True

/-- A202440 for n ≥ 1: the number of (n+2) X 3 binary arrays avoiding 001 and 110 in rows,
columns and nw-to-se diagonals; a(0) = 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    Set.ncard {l : List Row | l.length = n + 2 ∧ (∀ r ∈ l, rowOK r) ∧ Triples l}

def fourth (f : Nat → Int) : Int := f 4 - 4*f 3 + 6*f 2 - 4*f 1 + f 0

/-- Coefficients after multiplying the ordinary generating series by (1-x)^4. -/
noncomputable def productCoeff : Nat → Int
  | 0 => a 0
  | 1 => a 1 - 4*a 0
  | 2 => a 2 - 4*a 1 + 6*a 0
  | 3 => a 3 - 4*a 2 + 6*a 1 - 4*a 0
  | n + 4 => fourth (fun j => a (n+j))

/-- Coefficients of 2x(40-91x+76x²-25x³+2x⁴). -/
def numerator : Nat → Int
  | 1 => 80
  | 2 => -182
  | 3 => 152
  | 4 => -50
  | 5 => 4
  | _ => 0

/-- Barker's recurrence and generating function, for the number of arrays. -/
theorem main :
    (∀ n : Nat, fourth (fun j => (a (n+(j+2)) : Int)) = 0) ∧
    (∀ n : Nat, productCoeff n = numerator n) := by
  sorry

end OMA.S_oeis_a202440_c2
