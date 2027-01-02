-- corrects: oeis-a103138
import Mathlib

/-!
# A103138: Second column of the inverse of the Delannoy triangle

Source: https://oeis.org/A103138

This corrected edition fixes `oeis-a103138`, which bypassed the Delannoy triangle and its matrix
inverse and defined `a n` directly as the `n`-th coefficient of the generating function
`(1 - X * S(-X)) * (X * S(-X))`.
Here `delannoyRect r c` is the Delannoy array (number of lattice paths from `(0, 0)` to `(r, c)`
using steps `(1, 0)`, `(0, 1)`, `(1, 1)`), `delannoy n k` is the lower-triangular Delannoy
triangle (`delannoyRect (n - k) k` for `k ≤ n`, `0` otherwise), and `a n` is defined directly
as the second column (column index `1`) of the lower-triangular matrix inverse of `delannoy`,
satisfying `∑ k ∈ Finset.range (n + 1), delannoy n k * a k = if n = 1 then 1 else 0`.

The theorem `main` states:
1. The generating function identity from OEIS A103138:
   `PowerSeries.mk a = (1 - X * sNeg) * (X * sNeg)`, where `sNeg = S(-X)` and `S(X)` is the
   generating function of the large Schröder numbers A006318.
2. R. J. Mathar's conjectured recurrence (Dec 14 2011) for all `n ≥ 3`:
   `2*n*a(n) + (13*n - 20)*a(n-1) + (8*n - 27)*a(n-2) + (n - 5)*a(n-3) = 0`.

Not covered: Paul D. Hanna's functional equation `A(x*(1+x)/(1-x)) = x - x^2` (proved as an
intermediate lemma in the proof) and Vaclav Kotesovec's asymptotic formula.

Credit: @jes5199, @yhay81
-/

namespace OMA.S_oeis_a103138_c2

open PowerSeries

/-- Rectangular Delannoy numbers `d(r, c)`. -/
def delannoyRect : ℕ → ℕ → ℤ
  | 0, _ => 1
  | _, 0 => 1
  | r + 1, c + 1 => delannoyRect r (c + 1) + delannoyRect (r + 1) c + delannoyRect r c

/-- Lower-triangular Delannoy triangle `D(n, k)` (OEIS A008288). -/
def delannoy (n k : ℕ) : ℤ :=
  if k ≤ n then delannoyRect (n - k) k else 0

/-- Second column (column 1) of the inverse of the Delannoy triangle: the unique sequence
satisfying `∑ k ≤ n, delannoy n k * a k = δ_{n, 1}`. -/
def a (n : ℕ) : ℤ :=
  if n = 0 then 0
  else if n = 1 then 1
  else -(∑ k ∈ (Finset.range n).attach, delannoy n k.1 * a k.1)
termination_by n
decreasing_by exact Finset.mem_range.mp k.2

/-- The large Schröder numbers A006318. -/
def schroeder (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), catalan k * (n + k).choose (n - k)

/-- `S(-X)`, where `S` is the generating function of A006318. -/
noncomputable def sNeg : PowerSeries ℤ :=
  mk fun n => (-1) ^ n * (schroeder n : ℤ)

theorem main :
    PowerSeries.mk a = (1 - X * sNeg) * (X * sNeg) ∧
    (∀ n : ℕ, 3 ≤ n →
      2 * (n : ℤ) * a n + (13 * (n : ℤ) - 20) * a (n - 1) + (8 * (n : ℤ) - 27) * a (n - 2) +
        ((n : ℤ) - 5) * a (n - 3) = 0) := by
  sorry

end OMA.S_oeis_a103138_c2
