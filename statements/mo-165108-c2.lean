-- corrects: mo-165108
import Mathlib

/-!
The geometry asked for in https://mathoverflow.net/questions/165108.
We describe the whole complex projective cubic in homogeneous coordinates.
Write (x,y,z) = (u+w,v+w,w). Projection from [1:1:1] has direction
[u:v]. The quadratic term in the chart w=1 gives the tangent cone.
The three binary cubics below parametrize the curve without base points.
Equality of projective representatives is expressed by nonzero scaling.
-/
namespace OMA.S_mo_165108_c2

def F (x y z : ℂ) := (x+y+z)^3 - 27*x*y*z

def singular (x y z : ℂ) : Prop :=
  3*(x+y+z)^2 = 27*y*z ∧ 3*(x+y+z)^2 = 27*x*z ∧ 3*(x+y+z)^2 = 27*x*y

def Q (a b : ℂ) := a^2 - a*b + b^2
def Z (a b : ℂ) := -(a+b)^3
def X (a b : ℂ) := 9*a*Q a b + Z a b
def Y (a b : ℂ) := 9*b*Q a b + Z a b

theorem main :
    (∀ u v w : ℂ, F (u+w) (v+w) w = (u+v)^3 + 9*w*Q u v) ∧
    (∀ x y z : ℂ, F x y z = 0 → (singular x y z ↔ x = z ∧ y = z)) ∧
    ∃ r s : ℂ, r ≠ s ∧
      (∀ a b : ℂ, Q a b = (a-r*b)*(a-s*b)) ∧
      (∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
        F (X a b) (Y a b) (Z a b) = 0 ∧
        (X a b ≠ 0 ∨ Y a b ≠ 0 ∨ Z a b ≠ 0) ∧
        ((X a b = Z a b ∧ Y a b = Z a b) ↔ a = r*b ∨ a = s*b) ∧
        (Q a b ≠ 0 → ∃ k : ℂ, k ≠ 0 ∧
          X a b - Z a b = k*a ∧ Y a b - Z a b = k*b)) ∧
      (∀ x y z : ℂ, F x y z = 0 → (x ≠ z ∨ y ≠ z) →
        ∃ k : ℂ, k ≠ 0 ∧ X (x-z) (y-z) = k*x ∧
          Y (x-z) (y-z) = k*y ∧ Z (x-z) (y-z) = k*z) := by sorry

end OMA.S_mo_165108_c2
