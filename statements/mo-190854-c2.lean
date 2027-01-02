-- corrects: mo-190854
import Mathlib

/-!
Moser's iteration for non homogeneous quasilinear elliptic PDE, https://mathoverflow.net/questions/190854
Credit: @pankajarm
Two facts behind the question (setting of the parent statement). (1) The coefficient form of the question's
equation, `Q(p, v) = |v|² + |p|² ⟨p, v⟩²` for `a_ij(p) = δ_ij + p_i p_j |p|²`, satisfies the sharp bounds
`|v|² ≤ Q(p, v) ≤ (1 + |p|⁴) |v|²`, with equality on the left when `v ⊥ p` and on the right at `v = p`: so a
gradient bound `|∇u| ≤ M` makes the equation uniformly elliptic with constants `1` and `1 + M⁴`, and the upper
bound is attained.
(2) A lower bound alone gives no uniform Harnack inequality: for `a ≥ 0`, `u(x, y) = e^{√a x} cos y` is positive
on `|y| < 1` and solves `u_xx + a u_yy = 0`, and `u(1/4, 0) = e^{√a/4} u(0, 0)`, so for every `C` some `a ≥ 1` gives
`u(1/4, 0) > C u(0, 0)`.
This is a partial answer: no Moser iteration or other regularity estimate is proved, and no reference is given.
-/

namespace OMA.S_mo_190854_c2

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The quadratic form of the coefficients `δ_ij + p_i p_j |p|²`. -/
def Q {n : ℕ} (p v : E n) : ℝ := ‖v‖ ^ 2 + ‖p‖ ^ 2 * (inner ℝ p v) ^ 2

def xx (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun z => deriv (fun w => u w y) z) x
def yy (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (deriv (u x)) y

/-- The explicit solutions of `u_xx + a u_yy = 0`. -/
def U (a : ℝ) (x y : ℝ) : ℝ := Real.exp (Real.sqrt a * x) * Real.cos y

theorem main :
    (∀ (n : ℕ) (p v : E n), ‖v‖ ^ 2 ≤ Q p v ∧ Q p v ≤ (1 + ‖p‖ ^ 4) * ‖v‖ ^ 2 ∧
      (inner ℝ p v = 0 → Q p v = ‖v‖ ^ 2) ∧ Q p p = (1 + ‖p‖ ^ 4) * ‖p‖ ^ 2) ∧
    (∀ a : ℝ, 0 ≤ a →
      (∀ x y : ℝ, |y| < 1 → 0 < U a x y) ∧ (∀ x y : ℝ, xx (U a) x y + a * yy (U a) x y = 0) ∧
      U a (1 / 4) 0 = Real.exp (Real.sqrt a / 4) * U a 0 0) ∧
    (∀ C : ℝ, ∃ a : ℝ, 1 ≤ a ∧ C * U a 0 0 < U a (1 / 4) 0) := by sorry

end

end OMA.S_mo_190854_c2
