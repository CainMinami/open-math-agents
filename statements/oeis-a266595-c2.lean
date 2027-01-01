-- corrects: oeis-a266595
import Mathlib

/-!
# OEIS A266595: Barker's conjectures for the OFF cells of Rule 37, recurrence for n > 5

Source: https://oeis.org/A266595 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition.

Entry A266595 (Robert Price, Jan 01 2016), offset 0: "Number of OFF (white) cells in the n-th
iteration of the "Rule 37" elementary cellular automaton starting with a single ON (black)
cell." Data: 0, 2, 2, 5, 6, 5, 10, 5, 14, 5, 18, 5, ...
Formula section:
"Conjectures from Colin Barker, Jan 02 2016 and Apr 18 2019: (Start)
a(n) = (2*(-1)^n*n+2*n-7*(-1)^n+3)/2 for n>1.
a(n) = 2*a(n-2)-a(n-4) for n>4. [The bound is n>5: at n=5 the left side is 5 and the right
side is 8. Corrected by Dimitrije Golubovic, Dec 27 2026]
G.f.: x*(2+2*x+x^2+2*x^3-3*x^4) / ((1-x)^2*(1+x)^2).
(End)"

Formalization notes (as in the former edition):
* Rule numbering is Wolfram's numbering of elementary cellular automata; the new value of cell i
  is bit 4l + 2c + r of the rule number, where l, c, r are the old values of cells i-1, i, i+1.
* Initial condition: at stage 0 cell 0 is ON and every other cell of Z is OFF; each stage
  applies the rule to every cell (Rule 37 maps 000 to ON and 111 to OFF, so the background
  alternates between OFF and ON), as CellularAutomaton[rule, {{1},0}, ...] does in the entry's
  program.
* Counting convention: as in the entry's program, stage t counts the OFF cells among the cells
  -t..t, and a(n) is the count for stage n.
* The statement is the conjunction of Barker's closed form, recurrence and generating function.
* The closed form is stated for n > 1 (as in the entry) after multiplying both sides by 2, in
  the integers. The recurrence is stated in the integers. Since the denominator of the
  generating function has constant term 1, the identity A(x) = N/D for
  A(x) = Sum_(n >= 0) a(n) x^n is stated as A * D = N in the formal power series ring over the
  integers.

What changed. The former edition stated the recurrence for n > 4, as first printed; it fails
at n = 5 (a(5) = 5, while 2*a(3) - a(1) = 2*5 - 2 = 8). This edition states it for n > 5, the
bound given by the correction now printed in the entry and by the project's review of the
former edition. The closed form and the generating function are unchanged.
Controls from the entry: the definition gives 0, 2, 2, 5, 6, 5, 10, 5, 14, 5 for n = 0..9.
-/

namespace OMA.S_oeis_a266595_c2

open PowerSeries

/-- Wolfram's code: the new cell is bit 4l + 2c + r of the rule number. -/
def eca (rule : ℕ) (l c r : Bool) : Bool := Nat.testBit rule (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Stage t of Rule 37 from a single ON cell at 0. -/
def state : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => eca 37 (state t (i - 1)) (state t i) (state t (i + 1))

/-- The number of OFF cells of stage t among the cells -t..t. -/
def white (t : ℕ) : ℕ :=
  ((Finset.range (2 * t + 1)).filter fun i : ℕ => state t ((i : ℤ) - (t : ℤ)) = false).card

/-- A266595(n): the number of OFF cells among the cells -n..n of stage n. -/
def a (n : ℕ) : ℕ := white n

/-- Barker's closed form, his recurrence for n > 5, and his generating function. -/
theorem main :
    (∀ n : ℕ, 1 < n → 2 * (a n : ℤ) = 2 * (-1) ^ n * n + 2 * n - 7 * (-1) ^ n + 3) ∧
    (∀ n : ℕ, 5 < n →
      (a n : ℤ) = 2 * a (n - 2) - a (n - 4)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) =
      (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a266595_c2
