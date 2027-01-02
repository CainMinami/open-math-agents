-- corrects: mo-337202
import Mathlib

/-!
MathOverflow 337202. Use symmetric matrices X = [[u,v],[v,w]].
The ambient squared length is -s det X. In coordinates ((u+w)/2,(u-w)/2,v)
this has signs (-,+,+) for s=1 and (+,-,-) for s=-1. Its level -1
gives H² (positive sheet) and AdS₂ (the quadric, without unwrapping time).
We exhibit a common transitive group of isometries, effective modulo ±I,
with stabilizers SO(2) and SO(1,1). No claim about disconnected isometries.
The exact two-point chord formula gives the line element
(s dx² + dz²)/z² to second order, and distinguishes the signatures.
-/

namespace OMA.S_mo_337202_c2
noncomputable section

abbrev V := ℝ × ℝ × ℝ
abbrev M := ℝ × ℝ × ℝ × ℝ

def sl (g : M) : Prop := g.1*g.2.2.2 - g.2.1*g.2.2.1 = 1

def mul (g h : M) : M :=
  let (a,b,c,d) := g
  let (p,q,r,t) := h
  (a*p+b*r,a*q+b*t,c*p+d*r,c*q+d*t)

def act (g : M) (X : V) : V :=
  let (a,b,c,d) := g
  let (u,v,w) := X
  (a^2*u+2*a*b*v+b^2*w, a*c*u+(a*d+b*c)*v+b*d*w, c^2*u+2*c*d*v+d^2*w)

def surface (s : ℝ) (X : V) : Prop :=
  X.1*X.2.2-X.2.1^2 = s ∧ (s = 1 → 0 < X.1)

def chord (s : ℝ) (X Y : V) : ℝ :=
  s*((X.2.1-Y.2.1)^2-(X.1-Y.1)*(X.2.2-Y.2.2))

def chart (s x z : ℝ) : V := (1/z,x/z,(x^2+s*z^2)/z)

theorem main : ∀ s : ℝ, s = 1 ∨ s = -1 →
  (∀ g h, sl g → sl h → sl (mul g h) ∧ ∀ X, act (mul g h) X = act g (act h X)) ∧
  (∀ g, sl g → ∀ X Y, chord s (act g X) (act g Y) = chord s X Y) ∧
  (∀ X, surface s X ↔ ∃ g, sl g ∧ act g (1,0,s) = X) ∧
  (∀ a b c d : ℝ, sl (a,b,c,d) →
    (act (a,b,c,d) (1,0,s) = (1,0,s) ↔ c = -s*b ∧ d = a)) ∧
  (∀ g, sl g → ((∀ X, surface s X → act g X = X) ↔
    g = (1,0,0,1) ∨ g = (-1,0,0,-1))) ∧
  (∀ X, (surface s X ∧ 0 < X.1) ↔ ∃ x z : ℝ, 0 < z ∧ chart s x z = X) ∧
  ((∀ X, surface s X → 0 < X.1) ↔ s = 1) ∧
  (∀ x z y w : ℝ, 0 < z → 0 < w →
    chord s (chart s x z) (chart s y w) = (s*(x-y)^2+(z-w)^2)/(z*w)) := by sorry

end
end OMA.S_mo_337202_c2
