-- corrects: oeis-a001845
import Mathlib

/-!
# OEIS A001845: Centered octahedral numbers and their generating function

Source: https://oeis.org/A001845
Credit: @justusklocke-cloud, @yhay81

The parent statement `oeis-a001845` defined `a(n)` directly by the closed-form polynomial
`(2*n + 1) * (2*n^2 + 2*n + 3) / 3`, bypassing the combinatorial/geometric definition of
A001845 (the centered octahedral numbers, i.e., the crystal ball sequence for the 3-dimensional
cubic lattice `ℤ^3`, counting lattice points `(x, y, z) ∈ ℤ^3` with `|x| + |y| + |z| ≤ n`).

This corrected edition defines `centeredOctahedral n` directly as the cardinality of the
`L¹`-ball `{(x, y, z) ∈ ℤ^3 | |x| + |y| + |z| ≤ n}` and states:
1. the closed-form formula `a(n) = (2*n + 1) * (2*n^2 + 2*n + 3) / 3` for all `n : ℕ`, and
2. the generating function `(1 + X)^3 / (1 - X)^4` (recorded by Simon Plouffe in A001845),
   expressed with the unit denominator cleared as `PowerSeries.mk a * (1 - X)^4 = (1 + X)^3`.

Not covered: other equivalent characterizations in A001845 (such as Delannoy numbers `D(3, n)`,
sums of consecutive cubes `n^3 + (n+1)^3`, or higher-dimensional generalizations).
-/

namespace OMA.S_oeis_a001845_c2

/-- The centered octahedral number `a(n)` (OEIS A001845, offset 0): the number of lattice points
`(x, y, z) ∈ ℤ^3` at `L¹`-distance at most `n` from the origin. -/
noncomputable def centeredOctahedral (n : ℕ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
    fun p => |p.1| + |p.2.1| + |p.2.2| ≤ (n : ℤ)).card

/-- The centered octahedral numbers satisfy the closed-form formula
`(2*n + 1) * (2*n^2 + 2*n + 3) / 3` and the generating function
`PowerSeries.mk a * (1 - X)^4 = (1 + X)^3`. -/
theorem main :
    (∀ n : ℕ, (centeredOctahedral n : ℚ) =
      (2 * (n : ℚ) + 1) * (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + 3) / 3) ∧
    PowerSeries.mk (fun n => (centeredOctahedral n : ℚ)) * (1 - PowerSeries.X) ^ 4 =
      (1 + PowerSeries.X) ^ 3 := by
  sorry

end OMA.S_oeis_a001845_c2
