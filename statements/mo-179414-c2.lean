-- corrects: mo-179414
import Mathlib.Init

/-!
Quaternion-valued characters, https://mathoverflow.net/questions/179414
Credit: @pankajarm
Partial answer over rational coordinates. Mike Jury's construction along any
unit axis is multiplicative and norm preserving, and evaluation at i recovers
the axis. For the first two coordinate axes their pointwise product fails
multiplicativity on the unit circle, as suggested by nsrt's objection.
No real topological classification is claimed.
-/

namespace OMA.S_mo_179414_c2

abbrev Axis := Rat × Rat × Rat
abbrev C := Rat × Rat
abbrev H := Rat × Rat × Rat × Rat

def unit (q : Axis) := q.1^2 + q.2.1^2 + q.2.2^2 = 1
def nC (z : C) := z.1^2 + z.2^2
def nH (p : H) := p.1^2 + p.2.1^2 + p.2.2.1^2 + p.2.2.2^2

def mulC (z w : C) : C := (z.1*w.1-z.2*w.2, z.1*w.2+z.2*w.1)

def mulH (p q : H) : H :=
  let (a,b,c,d) := p
  let (e,f,g,h) := q
  (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)

def phi (q : Axis) (z : C) : H := (z.1,z.2*q.1,z.2*q.2.1,z.2*q.2.2)

def pointwise (z : C) := mulH (phi (1,0,0) z) (phi (0,1,0) z)

theorem main :
    (∀ q : Axis, unit q →
      (∀ z w, phi q (mulC z w) = mulH (phi q z) (phi q w)) ∧
      (∀ z, nH (phi q z) = nC z) ∧ phi q (0,1) = (0,q)) ∧
    ∃ z w : C, nC z = 1 ∧ nC w = 1 ∧
      pointwise (mulC z w) ≠ mulH (pointwise z) (pointwise w) := by sorry

end OMA.S_mo_179414_c2
