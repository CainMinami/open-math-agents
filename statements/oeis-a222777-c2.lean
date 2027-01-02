-- corrects: oeis-a222777
import Mathlib

/-!
# A222777: Barker's g.f. and closed formula, for the number of arrays

Source: https://oeis.org/A222777
Credit: completing edition by @pankajarm (former edition: oeis-a222777 on upstream main).

**The entry.** A222777 (offset 1; R. H. Hardin, Mar 05 2013): Number of n X 2 0..6 arrays with no
element equal to another at a city block distance of exactly two, and new values 0..6 introduced
in row major order. Data 2, 7, 34, 388, 6814, 148168, 3518434, ... Formula section:
  Empirical: a(n) = 39*a(n-1) - 399*a(n-2) + 1261*a(n-3) - 900*a(n-4) for n>6.
  Conjectures from Colin Barker, Aug 16 2018:
  G.f.: x*(2 - 71*x + 559*x^2 - 667*x^3 - 1779*x^4 + 660*x^5) / ((1 - x)*(1 - 4*x)*(1 - 9*x)*(1 - 25*x)).
  a(n) = 9/4 + 2^(2*n-3) + 5*3^(2*n-5) + (7/4)*5^(2*n-5) for n>2.

**What is stated.** An n X 2 array is `x : Fin n → Fin 2 → Fin 7`, with entry `x i j` in row `i`
and column `j` and values 0..6. `Good x` says: two entries whose cells are at city block distance
exactly two (|i - i'| + |j - j'| = 2) are different; and new values are introduced in row-major
order: for every entry, each smaller value occurs at an earlier place of the row-major order
(cell (i, j) has place `pos i j = 2 i + j`), so the first entry is 0 and each new value is the
least value not yet used. `coeff n` is the number of such arrays for n ≥ 1.
Empty case: the entry's offset is 1 and its g.f. has no constant term, so `coeff 0 = 0` (the
empty array is not counted).
The theorem is the former edition's main, word for word, about this count: Barker's g.f. with its
denominator 1 - 39x + 399x^2 - 1261x^3 + 900x^4 cleared (coefficient by coefficient, with the
former edition's `shift` and `numerator`), and four times Barker's closed formula at n = t + 3.

**Scope.** The clause of the source that the former edition leaves out is the entry's name, the
arrays. That edition defines the coefficients by a cell-by-cell recursion (`rows`, which carries the
number of colours used and the colours that block the next left and right cells) and proves both
formulas for the recursion; it does not define the arrays or prove that the recursion counts them.
This edition defines the arrays of the name and proves both formulas for their number. New here is
only that the recursion counts the arrays, in Lean; the two formulas for the recursion are the
former edition's.

**Earlier edition.** statements/oeis-a222777.lean and its merged proof proofs/oeis-a222777.lean on
upstream main (the statement's header names R. H. Hardin and Colin Barker as the sources of the
problem and the formulas). This edition keeps that main word for word and reuses that proof, with
credit, for the recursion.

**Earlier work.** Hardin's empirical recurrence and Barker's conjectures (2018) are in the entry.
No earlier Lean proof that the recursion counts the arrays was found: no oeis-a222777-c2 statement,
receipt or pull request (the project's list of taken editions), no chalu72 corrected branch, no
PythonProgrammer77 research note, none in the project's lane branches or pad; none found.
-/

namespace OMA.S_oeis_a222777_c2

/-- The place of cell (i, j) of an array with two columns in row-major order. -/
def pos {n : ℕ} (i : Fin n) (j : Fin 2) : ℕ := 2 * (i : ℕ) + j

/-- The conditions of the entry on an `n X 2` array `x` with entries in `0..6` (row `i`, column `j`):
no element equals another at city block distance exactly two, and new values are introduced in
row-major order (every value below an entry occurs at an earlier place). -/
def Good {n : ℕ} (x : Fin n → Fin 2 → Fin 7) : Prop :=
  (∀ (i i' : Fin n) (j j' : Fin 2), Nat.dist i i' + Nat.dist j j' = 2 → x i j ≠ x i' j') ∧
  (∀ (i : Fin n) (j : Fin 2) (c : Fin 7), c < x i j →
    ∃ (i' : Fin n) (j' : Fin 2), pos i' j' < pos i j ∧ x i' j' = c)

/-- A222777(n) for n ≥ 1, the number of such `n X 2` arrays; the entry's offset is 1 and its g.f. has
no constant term, so the coefficient at 0 is 0. -/
noncomputable def coeff (n : ℕ) : ℤ :=
  if n = 0 then 0 else (Nat.card {x : Fin n → Fin 2 → Fin 7 // Good x} : ℤ)

def shift (a : ℕ → ℤ) (j m : ℕ) := if j ≤ m then a (m-j) else 0

def numerator : ℕ → ℤ
  | 1 => 2 | 2 => -71 | 3 => 559 | 4 => -667 | 5 => -1779 | 6 => 660 | _ => 0

/-- The former edition's main, word for word, for the number of arrays: Barker's g.f. with the
denominator 1-39x+399x²-1261x³+900x⁴ cleared, and four times Barker's closed formula at n = t+3. -/
theorem main :
    (∀ m, coeff m - 39*shift coeff 1 m + 399*shift coeff 2 m
      - 1261*shift coeff 3 m + 900*shift coeff 4 m = numerator m) ∧
    (∀ t, 4*coeff (t+3) = 9 + 4*2^(2*t+3) + 20*3^(2*t+1) + 7*5^(2*t+1)) := by
  sorry

end OMA.S_oeis_a222777_c2
