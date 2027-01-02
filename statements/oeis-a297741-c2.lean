-- corrects: oeis-a297741
import Mathlib

/-!
# Squares that a (3,4)-leaper reaches in at most n moves (OEIS A297741)

Source: OEIS A297741, name: "The number of distinct positions on an infinite chessboard reachable by
the (3,4)-leaper in <= n moves." Formula section: "Conjecture: a(n) = 62*n^2 + 30*n - 55 for n >=
10. (...) G.f.: (1 + 6*x + 17*x^2 + 32*x^3 + 48*x^4 + 64*x^5 +
80*x^6 - 24*x^7 - 96*x^8 - 48*x^9 - 8*x^10 + 28*x^11 + 20*x^12 + 4*x^13) / (1 - x)^3. a(n) =
3*a(n-1) - 3*a(n-2) + a(n-3) for n>13."

**What was wrong.** The earlier file copied the quadratic formula as printed. It is shifted by one:
with the offset 0 of the entry, 62*n^2 + 30*n - 55 is a(n+1). For n = 10 it gives 6445 = a(11),
while a(10) = 5233. So the printed formula contradicts the data and the generating function. The
accepted disproof uses only this contradiction.

**What changed.** The quadratic formula is stated with the shift: a(n+1) = 62*n^2 + 30*n - 55 for n
>= 10. This is a repair of the printed formula. The other two conjectures are unchanged.

Notes.
* The eight moves are (3,4), (4,3) and the same with all signs. `ball n` is the set of squares
  reached in at most n moves, and a(0) = 1.
* The generating function is stated with the denominator multiplied out, in the integer power
  series. It implies the other two formulas.
* Checked by computer for n <= 60: a(n) = 1, 9, 41, 129, 321, 681, 1289, 2121, 3081, 4121, 5233,
  6445, ..., as in the entry, and the three formulas hold.
-/

namespace OMA.S_oeis_a297741_c2

open PowerSeries

/-- The eight moves of the (3,4)-leaper. -/
def moves : Finset (ℤ × ℤ) :=
  {(3, 4), (3, -4), (-3, 4), (-3, -4), (4, 3), (4, -3), (-4, 3), (-4, -3)}

/-- The squares that are reached from `(0, 0)` in at most `n` moves. -/
def ball : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0)}
  | n + 1 => ball n ∪ (ball n).biUnion fun p => moves.image fun d => p + d

/-- A297741. -/
def a (n : ℕ) : ℤ := ((ball n).card : ℤ)

/-- **Conjectures (A297741).** The quadratic formula (with the corrected index), the generating
function and the linear recurrence. -/
theorem main :
    (∀ n : ℕ, 10 ≤ n → a (n + 1) = 62 * (n : ℤ) ^ 2 + 30 * n - 55) ∧
    (PowerSeries.mk a : PowerSeries ℤ) * (1 - X) ^ 3 =
      1 + 6 * X + 17 * X ^ 2 + 32 * X ^ 3 + 48 * X ^ 4 + 64 * X ^ 5 + 80 * X ^ 6 - 24 * X ^ 7
        - 96 * X ^ 8 - 48 * X ^ 9 - 8 * X ^ 10 + 28 * X ^ 11 + 20 * X ^ 12 + 4 * X ^ 13 ∧
    ∀ n : ℕ, 13 < n → a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  sorry

end OMA.S_oeis_a297741_c2
