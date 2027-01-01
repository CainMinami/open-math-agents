-- corrects: oeis-a250857
import Mathlib

/-!
# A250857: Hardin's sextic and Barker's formulas, for the number of arrays

Source: https://oeis.org/A250857
Credit: completing edition by @pankajarm (former edition: statement submitted by @VestigeClub).

**The entry.** A250857 (offset 1; R. H. Hardin): Number of (5+1) X (n+1) 0..3 arrays with
nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j
direction. Data 54410, 291165, 1043885, 2955136, 7134786, ... Formula section:
  Empirical: a(n) = (763/18)*n^6 + (1949/3)*n^5 + (136493/36)*n^4 + (72691/6)*n^3
    + (693923/36)*n^2 + (43319/3)*n + 4096.
  Conjectures from Colin Barker, Nov 21 2018:
  G.f.: x*(54410 - 89705*x + 148340*x^2 - 141944*x^3 + 83994*x^4 - 28671*x^5 + 4096*x^6) / (1 - x)^7.
  a(n) = 7*a(n-1) - 21*a(n-2) + 35*a(n-3) - 35*a(n-4) + 21*a(n-5) - 7*a(n-6) + a(n-7) for n>7.

**What is stated.** A (5+1) X (n+1) array is `x : Fin 6 → Fin (n + 1) → Fin 4`, with entry `x i j`
in row `i` (0..5) and column `j` (0..n) and values 0..3. `Good x` says: for each pair of
consecutive columns j, j + 1, the difference x(i, j+1) - x(i, j) (computed in ℤ) is nondecreasing
as i increases by one (the i direction); and for each pair of consecutive rows i, i + 1, the value
min(x(i+1, j), x(i, j)) is nondecreasing as j increases by one (the j direction). These are the
entry's two conditions, with its x(i,j) - x(i,j-1) read at the column pair (j-1, j) and its
min(x(i,j), x(i-1,j)) at the row pair (i-1, i). `a n` is the number of such arrays, as a rational
number because the former edition's `a` is rational-valued.
Empty case: at n = 0 the array has one column and no condition applies, so a(0) = 4^6 = 4096; as
in the former edition, the sextic is claimed for n >= 1 only and the g.f. conjunct puts 0 at
index 0 (offset 1).
The theorem is the former edition's main, word for word, about this count: Hardin's sextic for
n >= 1, Barker's recurrence for n > 7, and Barker's g.f. with its denominator (1 - x)^7 cleared.

**Scope.** The clause of the source that the former edition leaves out is the entry's name, the
arrays. That edition defines a(n) by sums over two-row transfer counts (`stepOK`, `topWays`,
`extras`, `layer`) and proves the three formulas for those sums; its header argues in words that
the sums count the arrays, but no Lean statement or proof says so. This edition defines the arrays
of the name and proves the three formulas for their number.

**Earlier edition.** statements/oeis-a250857.lean on upstream main (submitted by @VestigeClub, per its
header) and its merged proof proofs/oeis-a250857.lean, which proves the three formulas for its sums.
This edition keeps that main word for word; its proof does not reuse that proof.

**Earlier work.** The sextic is Hardin's empirical formula and the g.f. and recurrence are Colin
Barker's conjectures (2018), all in the entry. No earlier Lean proof about the arrays themselves
was found: no oeis-a250857-c2 statement, receipt or pull request (the project's list of taken
editions), no chalu72 corrected branch, no PythonProgrammer77 research note, none in the project's
lane branches or pad; none found.
-/

namespace OMA.S_oeis_a250857_c2

/-- The entry's conditions on a `(5+1) X (n+1)` array `x` with entries in `0..3` (row `i` in `0..5`,
column `j` in `0..n`): for consecutive columns `j`, `j' = j + 1`, the difference `x(i,j') - x(i,j)` is
nondecreasing in the row index (i direction), and for consecutive rows `i`, `i' = i + 1`, the value
`min(x(i',j), x(i,j))` is nondecreasing in the column index (j direction). -/
def Good {n : ℕ} (x : Fin 6 → Fin (n + 1) → Fin 4) : Prop :=
  (∀ (i i' : Fin 6) (j j' : Fin (n + 1)), (i' : ℕ) = i + 1 → (j' : ℕ) = j + 1 →
    ((x i j' : ℕ) : ℤ) - (x i j : ℕ) ≤ ((x i' j' : ℕ) : ℤ) - (x i' j : ℕ)) ∧
  (∀ (i i' : Fin 6) (j j' : Fin (n + 1)), (i' : ℕ) = i + 1 → (j' : ℕ) = j + 1 →
    min (x i' j : ℕ) (x i j : ℕ) ≤ min (x i' j' : ℕ) (x i j' : ℕ))

/-- A250857(n): the number of such `6 X (n+1)` arrays, as a rational number. -/
noncomputable def a (n : ℕ) : ℚ := (Nat.card {x : Fin 6 → Fin (n + 1) → Fin 4 // Good x} : ℚ)

/-- The former edition's main, word for word, for the number of arrays: Hardin's sextic, Barker's
recurrence and Barker's generating function. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = 763/18*(n:ℚ)^6 + 1949/3*(n:ℚ)^5 +
      136493/36*(n:ℚ)^4 + 72691/6*(n:ℚ)^3 + 693923/36*(n:ℚ)^2 + 43319/3*(n:ℚ) + 4096) ∧
    (∀ n : ℕ, 7 < n → a n = 7*a (n-1) - 21*a (n-2) + 35*a (n-3) - 35*a (n-4) +
      21*a (n-5) - 7*a (n-6) + a (n-7)) ∧
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => if n = 0 then 0 else a n) * (1-X)^7 =
       X * (54410 - 89705*X + 148340*X^2 - 141944*X^3 + 83994*X^4 - 28671*X^5 + 4096*X^6)) := by
  sorry

end OMA.S_oeis_a250857_c2
