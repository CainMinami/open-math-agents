-- corrects: oeis-a177025
import Mathlib

/-!
# A177025: every positive integer is a number of polygonal representations, and the generating function

Source: https://oeis.org/A177025  (Vladimir Shevelev, May 01 2010. The two conjectures of the entry:
Comments, third line (the author's conjecture), and Formula, second line, Ilya Gutkovskiy, Apr 09 2020)
Credit: @pankajarm
Earlier work: the first conjecture is the entry author's (Shevelev, 2010); no proof of it was found in print
or in Lean. The second conjecture (Gutkovskiy, 2020) is, through the entry's formula
`a(n) = A129654(n) - 1`, the same as the generating function conjectured in A129654, which was already
proved in Lean on lefttosolve.com (problem oeis-a129654), and in the form below by the parent statement
oeis-a177025 (stated and proved by @ceejcake, Nov 2026). Defect of the parent: it stated only the generating
function, so it left out the entry's own conjecture "Every positive integer appears in the sequence", which
is the part of this problem that is not already in A129654. This edition states both conjectures, with the
parent's definitions and the parent's form of the generating function unchanged.

## The claim, in the source's words
> Number of ways to represent n as a polygonal number.
> Conjecture: Every positive integer appears in the sequence.
> G.f.: x * Sum_{k>=2} x^k / (1 - x^(k*(k + 1)/2)) (conjecture).

(offset 3; PARI program of the entry: `a(n) = sum(i=3, n, ispolygonal(n, i))`.)

## What is stated
* `polygonal s m` is the `m`-th `s`-gonal number `P(s, m) = ((s - 2) m^2 - (s - 4) m) / 2`, written
  `m + (s - 2) * (m * (m - 1) / 2)` (equal to it for `s ≥ 3`, `m ≥ 1`; the subtractions are in `ℕ` and
  are only used for `s ≥ 3`, `m ≥ 1`).
* `a n` is the number of pairs `(s, m)` with `3 ≤ s ≤ n`, `1 ≤ m ≤ n` and `P(s, m) = n`. For `n ≥ 3` these
  are all representations of `n` as a polygonal number with `s ≥ 3` sides: a representation has `m ≥ 2`
  (as `P(s, 1) = 1`), hence `s = P(s, 2) ≤ n` and `m ≤ P(s, m) = n`. For each `s` there is at most one
  `m`, so this is the entry's `sum(i=3, n, ispolygonal(n, i))`. The trivial representation
  `n = P(n, 2)` is counted (the entry: "Since n is always n-gonal number, a(n) >= 1"). The sequence has
  offset 3: only `a n` with `n ≥ 3` is a term.
* `main` is the conjunction of the two conjectures.
  First part: for every positive integer `v` there is an index `n ≥ 3` with `a n = v`.
  Second part: the generating function `Sum_{n ≥ 3} a(n) x^n`, a formal power series over `ℚ` (coefficients
  below degree 3 are `0`), equals `x * Sum_{k ≥ 2} x^k / (1 - x^(k (k + 1) / 2))`, where `1 / (1 - x^d)` is
  the inverse `(1 - X^d)⁻¹` in `ℚ⟦X⟧` and the infinite sum over `k ≥ 2` is the limit of its partial sums
  `2 ≤ k < N` in the coefficientwise topology on formal power series.
* Not covered: the entry's remark on the positions of the records (A063778).
-/

open Filter
open scoped Topology PowerSeries.WithPiTopology

namespace OMA.S_oeis_a177025_c2

/-- The `m`-th `s`-gonal number `P(s, m) = m + (s - 2) * m * (m - 1) / 2`. -/
def polygonal (s m : ℕ) : ℕ := m + (s - 2) * (m * (m - 1) / 2)

/-- `a n` is the number of ways to represent `n` as a polygonal number: the number of pairs
`(s, m)` with `s ≥ 3`, `m ≥ 1` and `P(s, m) = n` (A177025, offset 3). -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 3 n ×ˢ Finset.Icc 1 n).filter (fun p => polygonal p.1 p.2 = n)).card

/-- **The two conjectures of A177025.** Every positive integer appears in the sequence (Shevelev), and
the generating function `Sum_{n≥3} a(n) x^n` equals `x * Sum_{k>=2} x^k / (1 - x^(k*(k + 1)/2))`
(Gutkovskiy). -/
theorem main :
    (∀ v : ℕ, 1 ≤ v → ∃ n : ℕ, 3 ≤ n ∧ a n = v) ∧
    Tendsto
      (fun N : ℕ => (PowerSeries.X : PowerSeries ℚ) *
        ∑ k ∈ Finset.Ico 2 N,
          (PowerSeries.X : PowerSeries ℚ) ^ k * (1 - PowerSeries.X ^ (k * (k + 1) / 2))⁻¹)
      atTop
      (𝓝 (PowerSeries.mk (fun n : ℕ => if 3 ≤ n then (a n : ℚ) else 0))) := by
  sorry

end OMA.S_oeis_a177025_c2
