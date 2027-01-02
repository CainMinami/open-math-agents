-- corrects: mo-290245
import Mathlib

/-!
Non-linear first order ODE dy/dx = (Axy + By² + Cy)/(Dxy + Ey + Fx + G), https://mathoverflow.net/questions/290245
Credit: @pankajarm

The question asks for methods giving explicit solutions. This is a partial answer: the case `A = 0` (with `B, C ≠ 0`)
is solved by quadrature, and all straight-line solutions are found for arbitrary parameters. The general case is not
covered (Eremenko and Israel comment that no closed form is to be expected).
1. If `A = 0`, then `x` as a function of `y` satisfies a linear equation with integrating factor
   `M(y) = y^(F/C) (By + C)^(D/B - F/C)`. For a differentiable `y` on an open interval `(a, b)` with `y > 0` and
   `By + C > 0` there, and `x₀` in `(a, b)`, `main` says: `y` satisfies the equation (cleared of its denominator) on
   `(a, b)` IF AND ONLY IF
   `x = M(y) (x₀ / M(y₀) + ∫ from y₀ to y of (Et + G) / (t (Bt + C) M(t)) dt)` with `y = y(x)`, `y₀ = y(x₀)`.
2. For all parameters, the line `y = kx + m` satisfies the cleared equation for all `x` iff three explicit polynomial
   conditions hold. This corrects the last comment on the page, whose single condition is not sufficient (see the
   parent and its disproof).
Where the denominator is nonzero the cleared equation is the equation of the question.
-/

namespace OMA.S_mo_290245_c2

open Set

/-- `y` satisfies `y' (Dxy + Ey + Fx + G) = Axy + By² + Cy` at `x`. -/
def SolvesAt (A B C D E F G : ℝ) (y : ℝ → ℝ) (x : ℝ) : Prop :=
  deriv y x * (D * x * y x + E * y x + F * x + G) = A * x * y x + B * y x ^ 2 + C * y x

/-- The integrating factor `M(y) = y^(F/C) (By + C)^(D/B - F/C)`. -/
noncomputable def M (B C D F : ℝ) (t : ℝ) : ℝ := t ^ (F / C) * (B * t + C) ^ (D / B - F / C)

theorem main :
    (∀ (B C D E F G a b x₀ : ℝ) (y : ℝ → ℝ), B ≠ 0 → C ≠ 0 → x₀ ∈ Ioo a b →
      (∀ x ∈ Ioo a b, DifferentiableAt ℝ y x ∧ 0 < y x ∧ 0 < B * y x + C) →
      ((∀ x ∈ Ioo a b, SolvesAt 0 B C D E F G y x) ↔
        ∀ x ∈ Ioo a b, x = M B C D F (y x) *
          (x₀ / M B C D F (y x₀) +
            ∫ t in (y x₀)..(y x), (E * t + G) / (t * (B * t + C) * M B C D F t)))) ∧
    (∀ A B C D E F G k m : ℝ,
      (∀ x : ℝ, SolvesAt A B C D E F G (fun x => k * x + m) x) ↔
        k * (k * D) = k * (A + B * k) ∧
        k * (D * m + E * k + F) = m * (A + B * k) + k * (B * m + C) ∧
        k * (E * m + G) = m * (B * m + C)) := by sorry

end OMA.S_mo_290245_c2
