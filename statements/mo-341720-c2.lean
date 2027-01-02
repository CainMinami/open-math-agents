-- corrects: mo-341720
import Mathlib

/-!
MathOverflow 341720. Work with the concrete Lie superalgebra of operators
(the image of the representation). Homogeneous spanning generators need
not be independent. The parity involution and height operator separate
the two parities and the negative, zero and positive degrees respectively.
Closure under the supercommutator in End gives the super Jacobi identity
by associativity. No compactness assumption on the even part is made.
-/
namespace OMA.S_mo_341720_c2
noncomputable section
open Module
variable {I V : Type} [AddCommGroup V] [Module ℂ V]

structure Data (I V : Type) [AddCommGroup V] [Module ℂ V] where
  X : I → End ℂ V
  deg : I → ℤ
  odd : I → Bool
  parity : End ℂ V
  height : End ℂ V
  v : V
  wt : I → ℂ
  B : V → V → ℂ

namespace Data
variable (d : Data I V)

def piece (n : ℤ) (p : Bool) : Submodule ℂ (End ℂ V) :=
  Submodule.span ℂ {A | ∃ i, d.deg i = n ∧ d.odd i = p ∧ A = d.X i}

def bracket (i j : I) : End ℂ V :=
  d.X i * d.X j - if d.odd i && d.odd j then -(d.X j * d.X i) else d.X j * d.X i

def Triangular : Prop :=
  d.parity * d.parity = 1 ∧
  d.parity d.v = d.v ∧
  (∀ i, d.parity * d.X i = if d.odd i then -(d.X i * d.parity) else d.X i * d.parity) ∧
  (∀ i, d.height * d.X i - d.X i * d.height = (d.deg i : ℂ) • d.X i) ∧
  (∀ i j, d.bracket i j ∈ d.piece (d.deg i + d.deg j) (xor (d.odd i) (d.odd j)))

def Candidate : Prop :=
  d.B d.v d.v = 1 ∧
  (∀ x y, star (d.B x y) = d.B y x) ∧
  (∀ x y z, d.B x (y + z) = d.B x y + d.B x z) ∧
  (∀ x y (c : ℂ), d.B x (c • y) = c * d.B x y) ∧
  (∀ i, ∃ A ∈ d.piece (-d.deg i) (d.odd i), ∀ x y, d.B (d.X i x) y = d.B x (A y))

/-- Linear combinations of arbitrary words, including the empty word. -/
inductive Generated (allow : I → Prop) : V → Prop where
  | vac : Generated allow d.v
  | add {x y} : Generated allow x → Generated allow y → Generated allow (x + y)
  | smul (c : ℂ) {x} : Generated allow x → Generated allow (c • x)
  | act (i) {x} : allow i → Generated allow x → Generated allow (d.X i x)

def Lowest : Prop :=
  (∀ i, d.deg i < 0 → d.X i d.v = 0) ∧
  (∀ i, d.deg i = 0 → d.X i d.v = d.wt i • d.v) ∧
  (∀ x, d.Generated (fun i => 0 < d.deg i) x)

abbrev Words (I : Type) := FreeAlgebra ℂ I

def rep : Words I →ₐ[ℂ] End ℂ V := FreeAlgebra.lift ℂ d.X

def eval : Words I →ₗ[ℂ] V :=
  (LinearMap.applyₗ d.v).comp d.rep.toLinearMap

/-- Presentation of the lowest weight Verma module by a left ideal.
All linear dependencies are included. For each pair subtract any linear
expression for its superbracket from the corresponding quadratic word. -/
def rel (r : Words I) : Prop :=
  let g := FreeAlgebra.ι ℂ (X := I)
  let L := Submodule.span ℂ (Set.range g)
  (r ∈ L ∧ d.rep r = 0) ∨
  (∃ i j t, t ∈ L ∧ d.rep t = d.bracket i j ∧
    r = g i * g j - (if d.odd i && d.odd j then -(g j * g i) else g j * g i) - t) ∨
  (∃ i, d.deg i < 0 ∧ r = g i) ∨
  (∃ i, d.deg i = 0 ∧ r = g i - algebraMap ℂ (Words I) (d.wt i))

def relations : Submodule ℂ (Words I) :=
  Submodule.span ℂ {w | ∃ a r, d.rel r ∧ w = a * r}

/-- On Verma representatives the candidate form is pulled back by evaluation.
The first condition makes evaluation descend. Surjectivity and equality
of its kernel with the radical identify V with the quotient by null states. -/
def RadicalQuotient : Prop :=
  d.relations ≤ LinearMap.ker d.eval ∧ Function.Surjective d.eval ∧
  ∀ w, d.eval w = 0 ↔ ∀ u, d.B (d.eval u) (d.eval w) = 0

def PositiveOn (s : V → Prop) : Prop :=
  ∀ x, s x → x ≠ 0 → 0 < (d.B x x).re

end Data

theorem main : ∀ (I V : Type) [AddCommGroup V] [Module ℂ V] (d : Data I V),
    d.Triangular → d.Lowest → d.Candidate → d.RadicalQuotient →
    d.PositiveOn (d.Generated fun i => 0 < d.deg i ∧ d.odd i = true) →
    ∀ x, x ≠ 0 → 0 < (d.B x x).re := by sorry

end
end OMA.S_mo_341720_c2
