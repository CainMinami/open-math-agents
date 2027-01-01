-- corrects: mo-123038
import Mathlib

/-!
MathOverflow 123038, https://mathoverflow.net/questions/123038

Construct a multivalued solution in J²(ℝ²,ℝ). Use the first derivative
coordinates (p,q) themselves as global parameters on each sheet. Thus
(p,q) ↦ (X,Y,U,p,q,R,S,T) is a smooth embedding whenever the six
remaining coordinates are smooth (projection onto p,q is a smooth left
inverse). R,S,T stand for the xx,xy,yy jet coordinates. The three contact
forms are tested on every tangent vector (a,b) by differentiating lines.
The two sheets are separated by the sign of U and have the same base
image. No connectedness is required in the question.
-/
namespace OMA.S_mo_123038_c2

noncomputable section

def tangent (f : ℝ × ℝ → ℝ) (p q a b : ℝ) : ℝ :=
  deriv (fun t : ℝ => f (p + t*a, q + t*b)) 0

def IntegralSheet (X Y U R S T : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ X ∧ ContDiff ℝ ⊤ Y ∧ ContDiff ℝ ⊤ U ∧
  ContDiff ℝ ⊤ R ∧ ContDiff ℝ ⊤ S ∧ ContDiff ℝ ⊤ T ∧
  ∀ p q : ℝ, R (p,q)*T (p,q) - S (p,q)^2 = (1+p^2+q^2)^2 ∧
    ∀ a b : ℝ,
      tangent U p q a b = p*tangent X p q a b + q*tangent Y p q a b ∧
      a = R (p,q)*tangent X p q a b + S (p,q)*tangent Y p q a b ∧
      b = S (p,q)*tangent X p q a b + T (p,q)*tangent Y p q a b

theorem main : ∃ X Y U R S T : ℝ × ℝ → ℝ,
    IntegralSheet X Y U R S T ∧ IntegralSheet (-X) (-Y) (-U) (-R) (-S) (-T) ∧
    ∀ z, 0 < U z ∧ X z = (-X) (-z) ∧ Y z = (-Y) (-z) := by sorry

end
end OMA.S_mo_123038_c2
