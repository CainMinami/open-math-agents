-- corrects: mo-392724
import Mathlib.Init

/-!
Global sections for quiver representations, https://mathoverflow.net/questions/392724
Credit: @pankajarm
Partial answer to Pulcinella's question. For representations in coordinate
spaces over the two-element field, take the constant rank-one representation
as a structure object. Evaluating morphisms from it at 1 gives exactly
the families of vectors compatible with all arrows, with an explicit inverse.
The genus, degree and ramification questions remain open here.
-/

namespace OMA.S_mo_392724_c2

structure Diagram (V E : Type) where
  src : E → V
  dst : E → V
  coord : V → Type
  arrow : (e : E) → (coord (src e) → Bool) → (coord (dst e) → Bool)
  additive : ∀ e f g i,
    arrow e (fun j => Bool.xor (f j) (g j)) i = Bool.xor (arrow e f i) (arrow e g i)

variable {V E : Type} (D : Diagram V E)

def compatible (u : (v : V) → D.coord v → Bool) : Prop :=
  ∀ e : E, D.arrow e (u (D.src e)) = u (D.dst e)

def morphism (F : (v : V) → Bool → D.coord v → Bool) : Prop :=
  (∀ v x y i, F v (Bool.xor x y) i = Bool.xor (F v x i) (F v y i)) ∧
  ∀ e x, D.arrow e (F (D.src e) x) = F (D.dst e) x

def extend (u : (v : V) → D.coord v → Bool) (v : V) (a : Bool) (i : D.coord v) : Bool :=
  a && u v i

theorem main : ∀ {V E : Type} (D : Diagram V E),
    (∀ F, morphism D F →
      compatible D (fun v => F v true) ∧ extend D (fun v => F v true) = F) ∧
    (∀ u, compatible D u →
      morphism D (extend D u) ∧ (fun v => extend D u v true) = u) := by sorry

end OMA.S_mo_392724_c2
