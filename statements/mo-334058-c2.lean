-- corrects: mo-334058
import Mathlib.Init

/-!
Harmonic polynomials outside L², https://mathoverflow.net/questions/334058
Credit: @pankajarm
Partial answer formalizing Paul's Euclidean kernel obstruction for quadratics
a + bx + cx² with integer coefficients on the line. We use formal derivatives
and test L² by uniform boundedness of the explicit polynomial giving fifteen
times the square integral on [−r,r] for positive integer r. Only the zero
harmonic quadratic passes this test, while every harmonic quadratic has a
right-hand side passing it. The integration formula and Sobolev theory are external.
-/

namespace OMA.S_mo_334058_c2

abbrev Quad := Int × Int × Int

def D (p : Quad) : Quad := (p.2.1, 2*p.2.2, 0)

def mass15 (p : Quad) (r : Int) : Int :=
  let (a,b,c) := p
  30*(a*a*r) + 10*((b*b+2*a*c)*(r*r*r)) + 6*(c*c*(r*r*r*r*r))

def L2 (p : Quad) : Prop := ∃ B : Int, ∀ r : Int, 0 < r → mass15 p r ≤ B

theorem main : ∀ a b c : Int,
    (D (D (a,b,c)) = (0,0,0) ↔ c = 0) ∧
    (c = 0 → L2 (D (D (a,b,c))) ∧ (L2 (a,b,c) ↔ a = 0 ∧ b = 0)) := by sorry

end OMA.S_mo_334058_c2
