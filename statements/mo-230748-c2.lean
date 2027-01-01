-- corrects: mo-230748
import Mathlib

namespace OMA.S_mo_230748_c2

/-! MathOverflow 230748. On either half-plane y ≠ 0 set t = x/y.
The elliptic integral of the first kind below (lemniscatic variable)
turns the degree-zero equation (1+t⁴)g'' + 2t³g' = g into u'' = u.
This gives a closed form in special functions without a series. -/
noncomputable def elliptic (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, 1 / Real.sqrt (1 + s^4)

noncomputable def wave (k x y : ℝ) := Real.exp (k * elliptic (x / y))

def Solves (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, y ≠ 0 →
    DifferentiableAt ℝ (deriv (fun z => f z y)) x ∧
    DifferentiableAt ℝ (deriv (f x)) y ∧
    f x y = y^2 * deriv (deriv (fun z => f z y)) x +
      x^2 * deriv (deriv (f x)) y

theorem main :
    (∀ a b : ℝ, Solves (fun x y => a * wave 1 x y + b * wave (-1) x y)) ∧
    (∀ x y : ℝ, y ≠ 0 → 0 < wave 1 x y) ∧
    deriv (fun x => wave 1 x 1) 0 = 1 := by sorry

end OMA.S_mo_230748_c2
