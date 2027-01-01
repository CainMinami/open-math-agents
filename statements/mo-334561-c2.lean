-- corrects: mo-334561
import Mathlib

/-!
We use the combinatorial definition by closed generalised triangulations.
All tetrahedra here are positive and the face maps preserve local order.
Pairing opposite face parities therefore gives orientation and an edge
can never be glued to itself backwards. We use the standard spherical
vertex-link criterion E = T + V (see "An Edge-Based Framework for
Enumerating 3-Manifold Triangulations"). Indeed each vertex link is
a connected closed surface and their total Euler characteristic is
2E - 6T + 4T. Equality with 2V forces every link to be a sphere.

The question asks for a non-real partition function, an obstruction to
time reversal. We sum the additive exponents before applying the character.
-/
namespace OMA.S_mo_334561_c2

abbrev G := Fin 3

def twist (a b c : G) : G := if 3 ≤ b.val + c.val then a else 0

noncomputable def phase (a : G) : ℂ :=
  (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ a.val

/-- Faces indexed by the omitted vertex. -/
def fv : Fin 4 → Fin 3 → Fin 4 :=
  ![![1,2,3], ![0,2,3], ![0,1,3], ![0,1,2]]

/-- Edges in order 01,02,03,12,13,23. Each row lists short, short, long. -/
def fe : Fin 4 → Fin 3 → Fin 6 :=
  ![![3,5,4], ![1,5,2], ![0,4,2], ![0,3,1]]

structure Gluing (n v e : ℕ) where
  mate : Fin n × Fin 4 → Fin n × Fin 4
  vertex : Fin n → Fin 4 → Fin v
  edge : Fin n → Fin 6 → Fin e

variable {n v e : ℕ}

/-- A complete quotient labelling. Every label occurs, gluing preserves
labels, and every gluing-invariant Nat-valued function factors through
them (so even the characteristic function of an orbit does). -/
def ExactCells {k m : ℕ} (D : Gluing n v e) (inc : Fin 4 → Fin 3 → Fin k)
    (q : Fin n → Fin k → Fin m) : Prop :=
  (∀ z, ∃ t i, q t i = z) ∧
  (∀ t d j, q t (inc d j) = q (D.mate (t,d)).1 (inc (D.mate (t,d)).2 j)) ∧
  ∀ f : Fin n → Fin k → ℕ,
    (∀ t d j, f t (inc d j) = f (D.mate (t,d)).1 (inc (D.mate (t,d)).2 j)) →
    ∃ g : Fin m → ℕ, ∀ t i, f t i = g (q t i)

def ClosedOriented3 (D : Gluing n v e) : Prop :=
  0 < n ∧ Function.Involutive D.mate ∧
  (∀ p : Fin n × Fin 4, p.2.val % 2 ≠ (D.mate p).2.val % 2) ∧
  (∀ f : Fin n → ℕ, (∀ t d, f t = f (D.mate (t,d)).1) → ∀ t u, f t = f u) ∧
  ExactCells D fv D.vertex ∧ ExactCells D fe D.edge ∧ e = n + v

def Flat (D : Gluing n v e) (x : Fin e → G) : Prop :=
  ∀ t d, x (D.edge t (fe d 0)) + x (D.edge t (fe d 1)) = x (D.edge t (fe d 2))

noncomputable def DW (D : Gluing n v e) (w : G → G → G → G) : ℂ := by
  classical
  exact ((3 : ℂ) ^ v)⁻¹ * ∑ x : Fin e → G with Flat D x,
    phase (∑ t, w (x (D.edge t 0)) (x (D.edge t 3)) (x (D.edge t 5)))

theorem main :
    (∀ a b, phase (a+b) = phase a * phase b) ∧
    (∀ a, ‖phase a‖ = 1) ∧
    (∀ a b, twist 0 a b = 0 ∧ twist a 0 b = 0 ∧ twist a b 0 = 0) ∧
    (∀ a b c d, twist b c d + twist a (b+c) d + twist a b c =
      twist (a+b) c d + twist a b (c+d)) ∧
    (¬ ∃ f : G → G → ℂ, (∀ a b, f a b ≠ 0) ∧ ∀ a b c,
      phase (twist a b c) * f (a+b) c * f a b = f b c * f a (b+c)) ∧
    ∃ (n v e : ℕ) (D : Gluing n v e), ClosedOriented3 D ∧ (DW D twist).im ≠ 0 := by sorry

end OMA.S_mo_334561_c2
