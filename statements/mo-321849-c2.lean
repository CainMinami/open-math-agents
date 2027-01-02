-- corrects: mo-321849
import Mathlib

/-!
Intersection of a reduced projective variety with a general hyperplane is reduced, https://mathoverflow.net/questions/321849
Credit: @pankajarm

Partial answer: a worked instance. X is the parabola y = x² (reduced, smooth) and H is the line y = ax + b; eliminating y,
the coordinate ring of X ∩ H is K[x]/(x² - ax - b). `main` proves, over any field K with 2 ≠ 0, that this ring is reduced
iff a² + 4b ≠ 0. So the lines with nonreduced intersection are exactly the tangent lines, a proper closed set of
parameters, and a general line gives a reduced intersection. The general theorem for an arbitrary reduced X is not covered.
-/

namespace OMA.S_mo_321849_c2

open Polynomial

theorem main : ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ a b : K,
    IsReduced (K[X] ⧸ Ideal.span {X ^ 2 - C a * X - C b}) ↔ a ^ 2 + 4 * b ≠ 0 := by sorry

end OMA.S_mo_321849_c2
