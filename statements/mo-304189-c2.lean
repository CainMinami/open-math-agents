-- corrects: mo-304189
import Mathlib

/-!
# A degree reduction converse to Abhyankar–Moh–Suzuki

Source https://mathoverflow.net/questions/304189

Use the AMS divisibility test again after every strict elementary reduction.
Only positive degrees need reducing. For a fixed side the exponent and scalar
that cancel its leading term are forced, and the sum of degrees decreases.
Thus the extra degree checks form a finite test. In the question's cusp
example the first reduction exposes degrees 2 and 3.

The other part of P expresses k(f,g) = k(t) by clearing denominators:
t = p/q for p,q in k[f,g] with q nonzero. This handles the endpoint
where one generator has become constant.
-/

namespace OMA.S_mo_304189_c2

open Polynomial

variable {k : Type} [Field k]

def comparable (u : k[X] × k[X]) : Prop :=
  u.1.natDegree ∣ u.2.natDegree ∨ u.2.natDegree ∣ u.1.natDegree

def reduces (u v : k[X] × k[X]) : Prop :=
  0 < u.1.natDegree ∧ 0 < u.2.natDegree ∧
  ∃ (c : k) (n : ℕ),
    (v = (u.1 - C c * u.2 ^ n, u.2) ∧ v.1.natDegree < u.1.natDegree) ∨
    (v = (u.1, u.2 - C c * u.1 ^ n) ∧ v.2.natDegree < u.2.natDegree)

def P (f g : k[X]) : Prop :=
  (∃ p ∈ Algebra.adjoin k ({f, g} : Set k[X]),
   ∃ q ∈ Algebra.adjoin k ({f, g} : Set k[X]), q ≠ 0 ∧ X * q = p) ∧
  ∀ v, Relation.TransGen reduces (f, g) v → comparable v

theorem main : ∀ (k : Type) [Field k] [CharZero k] (f g : k[X]),
    (f.natDegree ∣ g.natDegree ∨ g.natDegree ∣ f.natDegree) →
    P f g → Algebra.adjoin k ({f, g} : Set k[X]) = ⊤ := by sorry

end OMA.S_mo_304189_c2
