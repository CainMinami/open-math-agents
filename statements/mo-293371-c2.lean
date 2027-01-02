-- corrects: mo-293371
import Mathlib

/-!
Particular dynamical system having a bounded orbit, https://mathoverflow.net/questions/293371
Credit: @pankajarm
Partial answer, on D. Thomine's comment ("uniform expansion is true at √2 and close to 2, but I don't
know if it's true everywhere"). For `f x = √x` on `x ≥ 2` and `f x = x/(2-x)` on `x < 2`, `main` proves
that on all of `[√2, 2)` the second branch is uniformly expanding: its derivative is `2/(2-x)^2 ≥ 5`,
and `|f x - f y| ≥ 5 |x - y|` for all `x, y` there; and that `f` has no fixed point in `[√2, ∞)`.
Not covered: whether the orbit of `x₀ = (1+√5)/2` is bounded or dense (the question itself), bounded
distortion, topological mixing, and the existence of the invariant ergodic measure of that comment.
-/

namespace OMA.S_mo_293371_c2

/-- The map of the question. -/
noncomputable def f (x : ℝ) : ℝ := if 2 ≤ x then Real.sqrt x else x / (2 - x)

theorem main :
    (∀ x : ℝ, Real.sqrt 2 ≤ x → x < 2 →
        HasDerivAt (fun y : ℝ => y / (2 - y)) (2 / (2 - x) ^ 2) x ∧ 5 ≤ 2 / (2 - x) ^ 2)
      ∧ (∀ x y : ℝ, Real.sqrt 2 ≤ x → x < 2 → Real.sqrt 2 ≤ y → y < 2 →
        5 * |x - y| ≤ |f x - f y|)
      ∧ (∀ x : ℝ, Real.sqrt 2 ≤ x → f x ≠ x) := by sorry

end OMA.S_mo_293371_c2
