-- corrects: mo-409053
import Mathlib

/-!
Rational points on surfaces, https://mathoverflow.net/questions/409053
Credit: @pankajarm
This is a partial answer: it settles the question for the base field `ℝ`, without any genericity assumption.
`surf` is the polynomial defining the surface `S` and `P` is the determinant from the question.
Part 1: over `ℝ`, if `deg P` is odd (in particular if `deg P = 7`), then `S` has a real point.
Part 2: the parity matters: for every even `n` there are real coefficients with `deg P = n` and no real point.
Other base fields, for example `ℚ`, are not treated.
-/

namespace OMA.S_mo_409053_c2

open Polynomial

/-- The left-hand side of the equation of `S` at the point `(x, y, t)`; `a i` is the polynomial `a_i`. -/
noncomputable def surf (a : Fin 6 → ℝ[X]) (x y t : ℝ) : ℝ :=
  (a 0).eval t * x ^ 2 + (a 1).eval t * (x * y) + (a 2).eval t * x
    + (a 3).eval t * y ^ 2 + (a 4).eval t * y + (a 5).eval t

/-- The determinant `P(t)` of the symmetric matrix of the conic bundle. -/
noncomputable def P (a : Fin 6 → ℝ[X]) : ℝ[X] :=
  Matrix.det !![a 0, C (1 / 2) * a 1, C (1 / 2) * a 2;
    C (1 / 2) * a 1, a 3, C (1 / 2) * a 4;
    C (1 / 2) * a 2, C (1 / 2) * a 4, a 5]

theorem main :
    (∀ a : Fin 6 → ℝ[X], Odd (P a).natDegree → ∃ x y t : ℝ, surf a x y t = 0) ∧
    (∀ n : ℕ, Even n → ∃ a : Fin 6 → ℝ[X], (P a).natDegree = n ∧
      ∀ x y t : ℝ, surf a x y t ≠ 0) := by sorry

end OMA.S_mo_409053_c2
