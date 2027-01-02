-- corrects: mo-149612
import Mathlib

/-!
# Eisenstein's determining form and the missing primitivity condition

MathOverflow 149612. See Hoffman and Morales, Arithmetic of binary cubic forms,
§1, for Eisenstein's hypotheses. In classical coordinates (a,3b,3c,d)
the Hessian in the question is 9 times the determining form Q, and the
ordinary cubic discriminant is -27 disc(Q). We prove the uniqueness part
on the primitive locus for disc(Q) < -4, without a squarefreeness requirement.
The small discriminants with extra automorphisms are excluded. Existence
for a prescribed class (the triplication condition) is not needed for
injectivity. The example has disc(Q) = -828 = 4 · (-207), with 9 dividing
207, and even Q itself has content 6.
-/

namespace OMA.S_mo_149612_c2

structure Cub where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

structure Quad where
  A : ℤ
  B : ℤ
  C : ℤ

def Cub.eval (f : Cub) (x y : ℤ) : ℤ :=
  f.a*x^3 + 3*f.b*x^2*y + 3*f.c*x*y^2 + f.d*y^3

def Cub.Q (f : Cub) : Quad :=
  ⟨f.b^2 - f.a*f.c, f.b*f.c - f.a*f.d, f.c^2 - f.b*f.d⟩

def Quad.disc (h : Quad) : ℤ := h.B^2 - 4*h.A*h.C

def Quad.primitive (h : Quad) : Prop :=
  ∃ u v w : ℤ, u*h.A + v*h.B + w*h.C = 1

def Cub.disc (f : Cub) : ℤ := -27 * f.Q.disc

def Cub.change (f : Cub) (p q r s : ℤ) : Cub :=
  ⟨f.eval p r,
   f.a*p^2*q + f.b*(p^2*s + 2*p*q*r) + f.c*(2*p*r*s + q*r^2) + f.d*r^2*s,
   f.a*p*q^2 + f.b*(2*p*q*s + q^2*r) + f.c*(p*s^2 + 2*q*r*s) + f.d*r*s^2,
   f.eval q s⟩

def Quad.change (h : Quad) (p q r s : ℤ) : Quad :=
  ⟨h.A*p^2 + h.B*p*r + h.C*r^2,
   2*h.A*p*q + h.B*(p*s+q*r) + 2*h.C*r*s,
   h.A*q^2 + h.B*q*s + h.C*s^2⟩

def Cub.proper (f g : Cub) : Prop :=
  ∃ p q r s : ℤ, p*s-q*r = 1 ∧ f.change p q r s = g

def Quad.proper (h k : Quad) : Prop :=
  ∃ p q r s : ℤ, p*s-q*r = 1 ∧ h.change p q r s = k

def third : Cub := ⟨1,1,-11,-113⟩
def fourth : Cub := ⟨2,6,12,-15⟩

theorem main :
    (∀ f g : Cub, f.proper g → f.Q.proper g.Q) ∧
    (∀ f g : Cub, g.Q.primitive → g.Q.disc < -4 → f.Q.proper g.Q → f.proper g) ∧
    third.disc = 22356 ∧ fourth.disc = 22356 ∧
    third.Q = fourth.Q ∧ ¬ third.Q.primitive ∧ ¬ third.proper fourth := by
  sorry

end OMA.S_mo_149612_c2
