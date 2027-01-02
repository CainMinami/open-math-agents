-- corrects: mo-444650
import Mathlib

/-!
MathOverflow 444650. Work on reduced affine cones over ℂ. Polynomial functions
are actual functions on the cone, so all equations of the cone are imposed.
A point derivation is extended arbitrarily off the polynomial functions.
The tangent space of a cone at a nonzero lift projects to the embedded
projective tangent space. Skew arrays store the six Plücker coordinates
redundantly, with indices in either order.
-/
namespace OMA.S_mo_444650_c2

abbrev V := Fin 4 → ℂ
abbrev W := Fin 4 → Fin 4 → ℂ

inductive Poly {A : Type} (L : Set (A → ℂ)) : (A → ℂ) → Prop
  | coord (f) : f ∈ L → Poly L f
  | const (c : ℂ) : Poly L (fun _ => c)
  | add {f g} : Poly L f → Poly L g → Poly L (fun a => f a + g a)
  | sub {f g} : Poly L f → Poly L g → Poly L (fun a => f a - g a)
  | mul {f g} : Poly L f → Poly L g → Poly L (fun a => f a * g a)

def closedBy {A : Type} (L : Set (A → ℂ)) (S : Set A) : Set A :=
  {x | ∀ f, Poly L f → (∀ y ∈ S, f y = 0) → f x = 0}

structure AtPoint {A : Type} (L : Set (A → ℂ)) (a : A) (D : (A → ℂ) → ℂ) : Prop where
  constant : ∀ c, D (fun _ => c) = 0
  add : ∀ {f g}, Poly L f → Poly L g → D (fun t => f t + g t) = D f + D g
  sub : ∀ {f g}, Poly L f → Poly L g → D (fun t => f t - g t) = D f - D g
  mul : ∀ {f g}, Poly L f → Poly L g →
    D (fun t => f t * g t) = D f * g a + f a * D g

def xs (X : Set V) : Set (X → ℂ) := {f | ∃ i, f = fun x => x.val i}
def ps (Y : Set W) : Set (Y → ℂ) := {f | ∃ i j, f = fun p => p.val i j}

def tangent (X : Set V) (x : X) : Set V :=
  {u | ∃ D, AtPoint (xs X) x D ∧ u = fun i => D (fun z => z.val i)}

def wedge (x v : V) : W := fun i j => x i * v j - x j * v i

/-- Smooth curve criterion away from the vertex: the tangent plane has
basis x,v. The local dimension condition excludes isolated projective points
via the absence of a polynomial separating a single ray. -/
def SmoothCurve (X : Set V) : Prop :=
  X.Nonempty ∧ (∃ x ∈ X, x ≠ 0) ∧ (∀ x ∈ X, ∀ c : ℂ, c • x ∈ X) ∧
  closedBy {f | ∃ i, f = fun x : V => x i} X = X ∧
  ∀ x : X, x.val ≠ 0 →
    (∀ f, Poly (xs X) f → f x ≠ 0 → ∃ y : X, f y ≠ 0 ∧ wedge x.val y.val ≠ 0) ∧
    ∃ v : V, wedge x.val v ≠ 0 ∧
      tangent X x = {u | ∃ a b : ℂ, u = a • x.val + b • v}

def Gauss (X : Set V) (x : X) (p : W) : Prop :=
  p ≠ 0 ∧ ∃ v ∈ tangent X x, p = wedge x.val v

def imageCone (X : Set V) : Set W :=
  {p | p = 0 ∨ ∃ x : X, Gauss X x p}

/-- Local polynomial lifts of both directions of the Gauss correspondence.
Clearing denominators and multiplying by a defining polynomial of a
principal open makes a lift zero outside that open. Zero lifts are allowed
away from the chosen point. Uniqueness is projective. -/
def GaussIso (X : Set V) (Y : Set W) : Prop :=
  (∀ x z : X, ∀ p, Gauss X x p → Gauss X z p → wedge x.val z.val = 0) ∧
  (∀ x : X, x.val ≠ 0 → ∃ F : X → Y,
    (∀ i j, Poly (xs X) (fun z => (F z).val i j)) ∧ (F x).val ≠ 0 ∧
    ∀ z, (F z).val ≠ 0 → Gauss X z (F z).val) ∧
  (∀ p : Y, p.val ≠ 0 → ∃ G : Y → X,
    (∀ i, Poly (ps Y) (fun q => (G q).val i)) ∧ (G p).val ≠ 0 ∧
    ∀ q, q.val ≠ 0 → (G q).val ≠ 0 → Gauss X (G q) q.val)

def tangentVariety (Y : Set W) : Set W :=
  closedBy {f | ∃ i j, f = fun p : W => p i j}
    {w | ∃ p : Y, p.val ≠ 0 ∧ ∃ D, AtPoint (ps Y) p D ∧
      w = fun i j => D (fun q => q.val i j)}

def quadric : Set W :=
  {p | (∀ i j, p i j + p j i = 0) ∧ p 0 1 * p 2 3 - p 0 2 * p 1 3 + p 0 3 * p 1 2 = 0}

theorem main : ∀ X : Set V, SmoothCurve X → GaussIso X (imageCone X) →
    tangentVariety (imageCone X) ⊆ quadric := by sorry

end OMA.S_mo_444650_c2
