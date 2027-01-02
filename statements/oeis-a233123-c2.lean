-- corrects: oeis-a233123
import Mathlib

/-!
# A233123: Hardin's recurrence and Barker's formulas, for the number of arrays

Source: https://oeis.org/A233123
Credit: completing edition by @pankajarm (former edition: statement formalized by @KoaOkano).

**The entry.** A233123 (offset 1; R. H. Hardin, Dec 04 2013): Number of n X 2 0..5 arrays with
no element x(i,j) adjacent to itself or value 5-x(i,j) horizontally or vertically, top left
element zero, and 1 appearing before 2 3 and 4, and 2 appearing before 3 in row major order
(unlabelled 6-colorings with no clashing color pairs). Data 1, 8, 80, 896, 10496, 124928,
1495040, ... Formula section:
  Empirical: a(n) = 16*a(n-1) - 48*a(n-2).
  Conjectures from Colin Barker, Mar 19 2018:
  G.f.: x*(1 - 8*x) / ((1 - 4*x)*(1 - 12*x)).
  a(n) = 2^(2*n-3) * (3^n+3) / 3.

**What is stated.** An n X 2 array is `x : Fin n → Fin 2 → Fin 6`, with entry `x i j` in row
`i` and column `j` and values 0..5. Two entries clash when they are equal or add up to 5
(`Clash`). `Good x` says: no two horizontally or vertically adjacent entries clash; the top left
element exists and is 0; every entry equal to 2, 3 or 4 has an entry 1 before it in row-major
order; every entry equal to 3 has an entry 2 before it. Cell (i, j) has place `pos i j = 2 i + j`
in row-major order. `a n` is the number of such n X 2 arrays.
Empty case: for n = 0 the empty array has no top left element, so it is not counted and
a(0) = 0, as in the entry's g.f., which has no constant term.
The theorem is the former edition's main, word for word, about this count: Hardin's recurrence
(written a(n+3) + 48 a(n+1) = 16 a(n+2) for all n), Barker's g.f. (denominator cleared; the
series starts at index 0, where a(0) = 0) and Barker's closed form at height n + 1
(6 a(n+1) = 4^n (3^(n+1) + 3), the same number as 2^(2(n+1)-3) (3^(n+1) + 3) / 3).

**Scope.** The clause of the source that the former edition leaves out is the entry's name, the
arrays. That edition defines a(n) by a transfer recursion over rows (`count`, with a flag that
records whether a 2 has appeared) and proves the three formulas for the recursion; it does not
define the arrays or prove that the recursion counts them. This edition defines the arrays of
the name and proves the three formulas for their number. New here is only that the recursion
counts the arrays, in Lean; the three formulas for the recursion are the former edition's.

**Earlier edition.** statements/oeis-a233123.lean on upstream main (formalization credited to
@KoaOkano in its header) and its merged proof proofs/oeis-a233123.lean, which proves the three
formulas for the recursion. This edition keeps that main word for word and reuses that proof,
with credit, for the recursion.

**Earlier work.** The recurrence is Hardin's empirical formula and the g.f. and closed form are
Colin Barker's conjectures (2018), all in the entry. No earlier Lean proof that the recursion
counts the arrays was found: no oeis-a233123-c2 statement, receipt or pull request (the
project's list of taken editions), no chalu72 corrected branch, no PythonProgrammer77 research
note, none in the project's lane branches or pad; none found.
-/

namespace OMA.S_oeis_a233123_c2
open PowerSeries

/-- Two entries clash when they are equal or add up to 5 (a colour and its complement). -/
def Clash (u v : Fin 6) : Prop := u = v ∨ (u : ℕ) + v = 5

/-- The place of cell (i, j) of an array with two columns in row-major order. -/
def pos {n : ℕ} (i : Fin n) (j : Fin 2) : ℕ := 2 * (i : ℕ) + j

/-- The conditions of the entry on an `n X 2` array `x` with entries in `0..5` (row `i`, column `j`):
no clash between horizontal or vertical neighbours, top left element zero, every 2, 3 or 4 after
some 1, and every 3 after some 2, in row-major order. -/
def Good {n : ℕ} (x : Fin n → Fin 2 → Fin 6) : Prop :=
  (∀ i : Fin n, ¬ Clash (x i 0) (x i 1)) ∧
  (∀ i i' : Fin n, (i' : ℕ) = i + 1 → ∀ j : Fin 2, ¬ Clash (x i j) (x i' j)) ∧
  (∃ h : 0 < n, x ⟨0, h⟩ 0 = 0) ∧
  (∀ (i : Fin n) (j : Fin 2), (x i j = 2 ∨ x i j = 3 ∨ x i j = 4) →
    ∃ (i' : Fin n) (j' : Fin 2), pos i' j' < pos i j ∧ x i' j' = 1) ∧
  (∀ (i : Fin n) (j : Fin 2), x i j = 3 →
    ∃ (i' : Fin n) (j' : Fin 2), pos i' j' < pos i j ∧ x i' j' = 2)

/-- A233123(n): the number of such `n X 2` arrays (a(0) = 0). -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {x : Fin n → Fin 2 → Fin 6 // Good x}

/-- The former edition's three formulas (Hardin's recurrence, Barker's g.f. and closed form),
for the number of arrays. -/
theorem main :
    (∀ n : ℕ, a (n+3)+48*a (n+1)=16*a (n+2)) ∧
    ((1-4*X)*(1-12*X)*(PowerSeries.mk (fun n => (a n : ℚ))) = X*(1-8*X)) ∧
    ∀ n : ℕ, 6*a (n+1) = 4^n*(3^(n+1)+3) := by
  sorry

end OMA.S_oeis_a233123_c2
