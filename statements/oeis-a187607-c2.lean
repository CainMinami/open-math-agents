-- corrects: oeis-a187607
import Mathlib

/-!
# A187607: the three-square tours themselves, counted

Source: https://oeis.org/A187607
Credit: completing edition by @pankajarm (former edition: statement by @VestigeClub, proof by @Genbox).

**The entry.** A187607 (offset 1, R. H. Hardin, Mar 11 2011): Number of 3-step one space for
components leftwards or up, two space for components rightwards or down asymmetric quasi-bishop's
tours (antidiagonal moves become knight moves) on an n X n board summed over all starting
positions. Data 0, 0, 9, 36, 100, 196, 324, 484, ... Formula section:
  Empirical: a(n) = 16*n^2 - 80*n + 100 for n>3.
  Conjectures from Colin Barker, Apr 25 2018: G.f.: x^3*(9 + 9*x + 19*x^2 - 5*x^3) / (1 - x)^3.
  a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) for n>6.
The example labels the three visited squares 1, 2 and 3.

**What is stated.** The board squares are the pairs `Fin n × Fin n` (column and row, counted from
zero, rightwards and downwards). A move changes each coordinate by one space leftwards or up (`-1`)
or two spaces rightwards or down (`+2`), chosen independently: the four moves of the list `moves`
below (the two diagonal ones are quasi-bishop moves, the two antidiagonal ones are knight moves). A
3-step tour is a sequence of three distinct squares, each reached from the one before by a move
(`IsTour`); a tour is a map `Fin 3 → Fin n × Fin n`, so its starting square is part of it and the
count `tourCount n` is summed over all starting positions, as the name says. Empty case: for
`n = 0` the board has no squares and `tourCount 0 = 0`; the statement holds for every `n`.

Scope. The first conjunct is new: the number of tours equals the former edition's `a n`, which is
defined by counting, for each ordered pair of moves, the starting squares that keep the three
squares on the board. The second conjunct is the former edition's theorem, word for word: Hardin's
empirical formula and Barker's g.f. and recurrence for `a`. Together they give the three formulas
for the number of tours.

**Earlier edition.** The former edition oeis-a187607 (statement by @VestigeClub; proof by @Genbox,
site PR 43316) defines `a n` through `moves`, `starts` and `placements` (copied here word for word)
and proves the three formulas for it. Its docstring explains informally why the placement count
counts each labelled tour once; it does not define the tours. This edition keeps that conjunct and
adds the count of the tours.

**Earlier work.** The formulas are R. H. Hardin's (empirical) and Colin Barker's (conjectures). No
Lean statement or proof of the tour count was found (upstream main has no oeis-a187607-c2, no site
receipt or pull request names it, and it is not on chalu72's corrected branches, PythonProgrammer77's
research branches or our lane branches). New here is only the Lean proof that the placement count
is the number of tours.
-/

namespace OMA.S_oeis_a187607_c2

/-- The four moves (former edition, word for word). -/
def moves : List (ℤ × ℤ) := [(-1,-1),(-1,2),(2,-1),(2,2)]

/-- Starting coordinates that keep `t`, `t + d`, `t + d + e` in `0 .. n - 1`
(former edition, word for word). -/
noncomputable def starts (n : ℕ) (d e : ℤ) : Finset ℤ :=
  Finset.Icc (-min 0 (min d (d+e))) ((n : ℤ)-1-max 0 (max d (d+e)))

/-- Number of starting squares for the ordered move pair `u, v` (former edition, word for word). -/
noncomputable def placements (n : ℕ) (u v : ℤ × ℤ) : ℕ :=
  if u = 0 ∨ v = 0 ∨ u+v = 0 then 0 else
    (starts n u.1 v.1).card * (starts n u.2 v.2).card

/-- The former edition's `a n` (word for word). -/
noncomputable def a (n : ℕ) : ℕ :=
  (moves.map (fun u => (moves.map (placements n u)).sum)).sum

/-- The displacement from the square `p` to the square `q`. -/
def disp {n : ℕ} (p q : Fin n × Fin n) : ℤ × ℤ :=
  (((q.1 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ), ((q.2 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ))

/-- A 3-step tour on the `n × n` board: three distinct squares, each reached from the previous
one by one of the four moves. -/
def IsTour (n : ℕ) (f : Fin 3 → Fin n × Fin n) : Prop :=
  Function.Injective f ∧ ∀ i : Fin 2, disp (f i.castSucc) (f i.succ) ∈ moves

/-- A187607(n): the number of 3-step tours on the `n × n` board, over all starting squares. -/
noncomputable def tourCount (n : ℕ) : ℕ :=
  Nat.card {f : Fin 3 → Fin n × Fin n // IsTour n f}

/-- The number of tours is the former edition's `a n`, and the former edition's theorem
(Hardin's formula, Barker's g.f. and recurrence) holds for `a`. -/
theorem main :
    (∀ n : ℕ, tourCount n = a n) ∧
    ((∀ n : ℕ, 3 < n → (a n : ℚ) = 16*(n:ℚ)^2-80*n+100) ∧
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => (a n : ℚ)) * (1-X)^3 =
       X^3 * (9+9*X+19*X^2-5*X^3)) ∧
    (∀ n : ℕ, 6 < n → (a n : ℚ) = 3*a (n-1)-3*a (n-2)+a (n-3))) := by
  sorry

end OMA.S_oeis_a187607_c2
