-- corrects: mo-322707
import Mathlib

/-!
MathOverflow 322707, Geometric genus after projection.
The two displayed cubics are collected in powers of z. We test the premise
behind the reported genera 3 and 4 on the actual example over ℂ.
The plane equation is D² P(x,y,N/D) with denominators cleared.
Even on reduced point sets projection cannot be birational, since an
inverse on dense opens would give injectivity on a dense subset.
The coordinate ring also detects the nonreduced structure.
-/
namespace OMA.S_mo_322707_c2
open MvPolynomial
noncomputable section

variable {R : Type} [CommRing R]

def N (x y : R) := 2842*x^3 + x^2*(647*y-777) - 2*x*y*(69*y+34) + y^2*(2093*y+601)
def D (x y : R) := 22778*x^2 + 2*x*(10163*y+980) + 4*y*(527*y+490)
def P₀ (x y : R) := 37828*x^3 + 7*x^2*(4488*y-749) +
  x*(15239*y^2+3*y*889) + y^2*(21987*y+6482)
def P₁ (x y : R) := 7*x^2*26516 + x*(3*y*53285+15120) + y*(11419*y+15120)
def P₂ (x y : R) := 2520*(x+y)
def F (x y z : R) := N x y - D x y*z
def P (x y z : R) := P₀ x y - P₁ x y*z + P₂ x y*z^2
def plane (x y : R) := P₀ x y*D x y^2 - P₁ x y*N x y*D x y + P₂ x y*N x y^2

abbrev Poly := MvPolynomial (Fin 3) ℂ
abbrev Point := Fin 3 → ℂ
def equations : Ideal Poly :=
  Ideal.span {F (X 0) (X 1) (X 2), P (X 0) (X 1) (X 2)}
def curve : Set Point := {p | F (p 0) (p 1) (p 2) = 0 ∧ P (p 0) (p 1) (p 2) = 0}
def project (p : Point) := (p 0, p 1)

/-- Relative Zariski density by equality of vanishing ideals. -/
def denseInCurve (S : Set Point) : Prop :=
  S ⊆ curve ∧ ∀ q : Poly, (∀ p ∈ S, eval p q = 0) → ∀ p ∈ curve, eval p q = 0

theorem main :
    ¬ IsReduced (Poly ⧸ equations) ∧
    (∀ p ∈ curve, plane (p 0) (p 1) = 0) ∧
    (∀ x y : ℂ, D x y ≠ 0 →
      (plane x y = 0 ↔ ∃! z : ℂ, ![x,y,z] ∈ curve)) ∧
    (∀ S : Set Point, denseInCurve S → ¬ Set.InjOn project S) := by sorry

end
end OMA.S_mo_322707_c2
