-- corrects: mo-7471
import Mathlib

/-!
MathOverflow 7471, Adamchik & Jeffrey, equations (5)–(7), (11)–(14).
The cubic resultant is the product of the cubic evaluated at the two
roots of the monic quadratic in x. The division step requires p ≠ 0.
For the quintic we use arbitrary roots with multiplicities. By Viète,
top₄ and top₃ are the coefficients of X⁴ and X³ in the monic product.
The constant term is unrestricted and does not enter the conditions.
-/
namespace OMA.S_mo_7471_c2

def top₄ (a b c d e : ℂ) : ℂ := -(a + b + c + d + e)

def top₃ (a b c d e : ℂ) : ℂ := a*b + a*c + a*d + a*e + b*c + b*d + b*e + c*d + c*e + d*e

def top₂ (a b c d e : ℂ) : ℂ := -(a*b*c + a*b*d + a*b*e + a*c*d + a*c*e + a*d*e + b*c*d + b*c*e + b*d*e + c*d*e)

def top₁ (a b c d e : ℂ) : ℂ := a*b*c*d + a*b*c*e + a*b*d*e + a*c*d*e + b*c*d*e

def T (α β x : ℂ) : ℂ := x^2 + α*x + β

noncomputable def R (p q α y : ℂ) : ℂ :=
  y^3 + (p*α^2 - p^2/3 + 3*α*q)*y + 2/3*α^2*p^2 - α^3*q + q^2 + α*p*q + 2/27*p^3

theorem main :
    (∀ p q α x : ℂ, R p q α (-(T α (2*p/3) x)) =
      (x^3 + p*x + q) * ((-α-x)^3 + p*(-α-x) + q)) ∧
    (∀ p q α y : ℂ, p ≠ 0 → p*α^2 - p^2/3 + 3*α*q = 0 →
      (R p q α y = 0 ↔ y^3 = 9*q^3*α/p^2 + 4/3*α*p*q - 8/27*p^3 - 2*q^2)) ∧
    (∀ a b c d e α β : ℂ,
      let A := top₄ a b c d e
      let B := top₃ a b c d e
      let C := top₂ a b c d e
      let D := top₁ a b c d e
      let f := T α β
      (top₄ (f a) (f b) (f c) (f d) (f e) = 0 ∧
       top₃ (f a) (f b) (f c) (f d) (f e) = 0) ↔
      (α*A - 5*β + 2*B - A^2 = 0 ∧
       α^2*B - 10*β^2 + α*(3*C - B*A) + 2*D - 2*C*A + B^2 = 0)) := by
  sorry

end OMA.S_mo_7471_c2
