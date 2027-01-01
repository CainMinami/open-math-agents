-- corrects: mo-186726
import Mathlib

/-!
MathOverflow 186726. To refute the proposed three-way equivalence it suffices
to separate conditions 2 and 3, independently of the meaning of "ordinary".
We test them on projective cubics in P⁴ with coordinates [x:y:z:s:t].
The centre is the reduced singular locus L = {x=y=z=0}, a smooth P¹.
All tests below are in homogeneous coordinates over ℂ.

The three coefficients of the normal quadratic are linear forms in s,t.
We require order exactly two at every point of L. Thus the fibre of the
projectivized normal cone is the conic in P² cut out by that quadratic.
-/
namespace OMA.S_mo_186726_c2

structure Cubic where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  f : ℂ
  g : ℂ

def quad (p : Cubic) (x y z s t : ℂ) :=
  (p.a*s + p.b*t)*x^2 + (p.c*s + p.d*t)*y^2 + (p.e*s + p.f*t)*z^2

def equation (p : Cubic) (x y z s t : ℂ) :=
  quad p x y z s t + p.g*z^3

/-- A nonzero cubic is reducible iff it has a linear factor, equivalently
its zero set contains a hyperplane. -/
def irreducibleCubic (p : Cubic) : Prop :=
  ∀ a b c d e : ℂ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) →
    ∃ x y z s t : ℂ, a*x + b*y + c*z + d*s + e*t = 0 ∧ equation p x y z s t ≠ 0

def orderTwo (p : Cubic) : Prop :=
  ∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) →
    p.a*s + p.b*t ≠ 0 ∨ p.c*s + p.d*t ≠ 0 ∨ p.e*s + p.f*t ≠ 0

/-- Nonvanishing of at least one of the five partials in x,y,z,s,t
of Q + r g z³. At r=1 these are the original cubic's partials. -/
def nonRadial (p : Cubic) (x y z s t r : ℂ) : Prop :=
  2*(p.a*s + p.b*t)*x ≠ 0 ∨ 2*(p.c*s + p.d*t)*y ≠ 0 ∨
  2*(p.e*s + p.f*t)*z + 3*r*p.g*z^2 ≠ 0 ∨
  p.a*x^2 + p.c*y^2 + p.e*z^2 ≠ 0 ∨ p.b*x^2 + p.d*y^2 + p.f*z^2 ≠ 0

def singularLine (p : Cubic) : Prop :=
  ∀ x y z s t : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) →
    ((equation p x y z s t = 0 ∧ ¬ nonRadial p x y z s t 1) ↔
      x = 0 ∧ y = 0 ∧ z = 0)

/-- Only normal directions [x:y:z] are used. The base point is fixed
when taking the Jacobian of the fibre. -/
def normalSmooth (p : Cubic) : Prop :=
  ∀ x y z s t : ℂ, (s ≠ 0 ∨ t ≠ 0) → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
    quad p x y z s t = 0 →
    2*(p.a*s + p.b*t)*x ≠ 0 ∨ 2*(p.c*s + p.d*t)*y ≠ 0 ∨
    2*(p.e*s + p.f*t)*z ≠ 0

/-- Blow-up coordinates map to ([rx:ry:rz:s:t],[x:y:z]).
Removing r² gives Q + r g z³. These representatives cover every chart,
with two free scalings (normalize one direction coordinate and one target
coordinate). Thus Jacobian ranks can be tested upstairs. For r ≠ 0 all
six partials are available. On E = {r=0} independence from dr requires
one of the other five partials, including the base derivatives. -/
def resolvedTransverse (p : Cubic) : Prop :=
  ∀ x y z s t r : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) →
    quad p x y z s t + r*p.g*z^3 = 0 →
    nonRadial p x y z s t r ∨ (r ≠ 0 ∧ p.g*z^3 ≠ 0)

theorem main : ∀ p : Cubic, irreducibleCubic p → singularLine p → orderTwo p →
    (normalSmooth p ↔ resolvedTransverse p) := by sorry

end OMA.S_mo_186726_c2
