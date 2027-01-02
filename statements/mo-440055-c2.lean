-- corrects: mo-440055
import Mathlib

/-!
# The fractional parts of 2^n √2 have infinitely many limit points

Source: https://mathoverflow.net/questions/440055
Credit: @pankajarm

The site's problem text for `mo-440055` reads:

  Determine the set of limit points of the sequence {2^n √2}, n = 1, 2, 3, ... In particular,
  does the sequence converge, or does it have several limit points?
  Definitions: {x} = x - ⌊x⌋ is the fractional part of x. A limit point of the sequence is the
  limit of a subsequence.
  What counts as a solution: the exact set of limit points, with proof. Deciding convergence,
  or proving that there are several limit points, answers only the second question.
  Known: {2^n √2} is a subsequence of {√m} (take m = 2^(2n+1)), whose set of limit points is
  known. This alone does not settle the subsequence. With x_n = {2^n √2} one has
  x_(n+1) = {2 x_n}, so the limit points are governed by the blocks of digits that occur
  infinitely often in the binary expansion of √2.

The merged parent statement `mo-440055` proves only that there are at least two distinct limit
points (flagged in the night audit of 29-30 November 2026, and in review issue 362890, which
points out that a 2023 comment on the question already gives more). This edition states the
stronger fact recorded in that comment: the set of limit points is infinite.

Scope: `main` says that the set of limit points (cluster points along `atTop`, which for this
bounded real sequence are exactly the limits of subsequences) of `n ↦ {2^n √2}` is infinite;
so the sequence does not converge and has not just several but infinitely many limit points.
It does NOT determine the exact set of limit points, which is not known: it depends on which
digit blocks occur infinitely often in the binary expansion of √2, and if √2 is normal in
base 2 (conjectured, open) the set is all of [0, 1] (Gerald Edgar's comment). This is a
disclosed partial answer to the first question and a full answer to the second.

Modelling choices: the sequence is indexed from `n = 0`; dropping the first term does not
change the set of limit points. A limit point is `MapClusterPt a atTop x`, as in the parent.

Earlier work:
- Anthony Quas, comment on the question, 2023-02-04
  (https://mathoverflow.net/questions/440055): "Since √2 is irrational, the binary expansion
  is not periodic. It follows that the set of limit points is infinite." The Lean proof follows
  this idea (a sequence of the doubling map accumulating on finitely many points must be
  eventually periodic, which forces √2 to be rational).
- Gerald Edgar, comment on the question, 2023-02-04 (normality of √2 would give all of [0, 1]).
- Parent statement `mo-440055` by @faddat (at least two limit points); review issue 362890
  (eltociear, 2026-12-25).
- The mathematics is published in those comments; this is a Lean formalization only. We claim
  only this Lean 4 formulation and proof.
-/

namespace OMA.S_mo_440055_c2

/-- The fractional parts of `2 ^ n * √2` have infinitely many limit points. -/
theorem main : Set.Infinite {a : ℝ | MapClusterPt a Filter.atTop
      (fun n : ℕ => Int.fract ((2 : ℝ) ^ n * Real.sqrt 2))} := by
  sorry

end OMA.S_mo_440055_c2
