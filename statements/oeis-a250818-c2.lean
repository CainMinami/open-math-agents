-- corrects: oeis-a250818
import Mathlib

/-!
# A250818: Hardin's quartic and Barker's formulas, for the number of arrays

Source: https://oeis.org/A250818
Credit: completing edition by @pankajarm (former edition: statement submitted by @VestigeClub).

**The entry.** A250818 (offset 1; R. H. Hardin): Number of (6+1) X (n+1) 0..2 arrays with
nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j
direction. Data 13449, 42769, 102393, 207831, 377857, ... Formula section:
  Empirical: a(n) = 136*n^4 + 1225*n^3 + 4402*n^2 + 5499*n + 2187.
  Conjectures from Colin Barker, Nov 21 2018:
  G.f.: x*(13449 - 24476*x + 23038*x^2 - 10934*x^3 + 2187*x^4) / (1 - x)^5.
  a(n) = 5*a(n-1) - 10*a(n-2) + 10*a(n-3) - 5*a(n-4) + a(n-5) for n>5.

**What is stated.** A (6+1) X (n+1) array is `x : Fin 7 → Fin (n + 1) → Fin 3`, with entry `x i j`
in row `i` (0..6) and column `j` (0..n) and values 0..2. `Good x` says: for each pair of
consecutive columns j, j + 1, the difference x(i, j+1) - x(i, j) (computed in ℤ) is nondecreasing
as i increases by one (the i direction); and for each pair of consecutive rows i, i + 1, the value
min(x(i+1, j), x(i, j)) is nondecreasing as j increases by one (the j direction). These are the
entry's two conditions, with its x(i,j) - x(i,j-1) read at the column pair (j-1, j) and its
min(x(i,j), x(i-1,j)) at the row pair (i-1, i). `a n` is the number of such arrays.
Empty case: at n = 0 the array has one column and no condition applies, so a(0) = 3^7 = 2187,
the former edition's value; as there, the g.f. conjunct puts 0 at index 0 (offset 1).
The theorem is the former edition's main, word for word, about this count: Hardin's quartic for
n >= 1, Barker's recurrence for n > 5, and Barker's g.f. with its denominator (1 - x)^5 cleared.

**Scope.** The clause of the source that the former edition leaves out is the entry's name, the
arrays. That edition defines a(n) by a recursion over base-3 column codes (`tails`, `changes`,
`countFrom`) and proves the three formulas for the recursion; its header argues in words that the
recursion counts the arrays, but no Lean statement or proof says so. This edition defines the
arrays of the name and proves the three formulas for their number. New here is only that the
recursion counts the arrays, in Lean; the three formulas for the recursion are the former
edition's.

**Earlier edition.** statements/oeis-a250818.lean on upstream main (submitted by @VestigeClub, per its
header) and its merged proof proofs/oeis-a250818.lean, which proves the three formulas for the
recursion by a kernel check over the 2187 column codes. This edition keeps that main word for word
and reuses that proof, with credit, for the recursion.

**Earlier work.** The quartic is Hardin's empirical formula and the g.f. and recurrence are Colin
Barker's conjectures (2018), all in the entry. No earlier Lean proof that the recursion counts the
arrays was found: no oeis-a250818-c2 statement, receipt or pull request (the project's list of
taken editions), no chalu72 corrected branch, no PythonProgrammer77 research note, none in the
project's lane branches or pad; none found.
-/

namespace OMA.S_oeis_a250818_c2

/-- The entry's conditions on a `(6+1) X (n+1)` array `x` with entries in `0..2` (row `i` in `0..6`,
column `j` in `0..n`): for consecutive columns `j`, `j' = j + 1`, the difference `x(i,j') - x(i,j)` is
nondecreasing in the row index (i direction), and for consecutive rows `i`, `i' = i + 1`, the value
`min(x(i',j), x(i,j))` is nondecreasing in the column index (j direction). -/
def Good {n : ℕ} (x : Fin 7 → Fin (n + 1) → Fin 3) : Prop :=
  (∀ (i i' : Fin 7) (j j' : Fin (n + 1)), (i' : ℕ) = i + 1 → (j' : ℕ) = j + 1 →
    ((x i j' : ℕ) : ℤ) - (x i j : ℕ) ≤ ((x i' j' : ℕ) : ℤ) - (x i' j : ℕ)) ∧
  (∀ (i i' : Fin 7) (j j' : Fin (n + 1)), (i' : ℕ) = i + 1 → (j' : ℕ) = j + 1 →
    min (x i' j : ℕ) (x i j : ℕ) ≤ min (x i' j' : ℕ) (x i j' : ℕ))

/-- A250818(n): the number of such `7 X (n+1)` arrays. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {x : Fin 7 → Fin (n + 1) → Fin 3 // Good x}

/-- The former edition's main, word for word, for the number of arrays: Hardin's quartic, Barker's
recurrence and Barker's generating function. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = 136*n^4 + 1225*n^3 + 4402*n^2 + 5499*n + 2187) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 5*a (n-1) - 10*a (n-2) +
      10*a (n-3) - 5*a (n-4) + a (n-5)) ∧
    (let X : PowerSeries ℤ := PowerSeries.X
     PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) * (1-X)^5 =
       X * (13449 - 24476*X + 23038*X^2 - 10934*X^3 + 2187*X^4)) := by
  sorry

end OMA.S_oeis_a250818_c2
