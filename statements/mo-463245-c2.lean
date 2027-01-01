-- corrects: mo-463245
import Mathlib
namespace OMA.S_mo_463245_c2

/-!
Fixed total space classification, MathOverflow 463245.

We use open product parametrizations of entire inverse images of open
sets. The model carries graphs of operations. For principal bundles the
graphs are left translations, for vector bundles addition and homotheties.
Thus changes of coordinates are respectively equivariant and linear.
For surjective coverings the discrete sheet set can vary from chart to chart.

The classifier uses only relations on E. Its local test involves neither
a base space nor a projection, and does not assume transitivity.
-/

abbrev Graphs (I E : Type) := I → E → E → E → Prop

structure Model (I : Type) where
  F : Type
  top : TopologicalSpace F
  inhabited : Nonempty F
  ops : Graphs I F

instance {I : Type} (m : Model I) : TopologicalSpace m.F := m.top

def principal (G : Type) [Group G] [TopologicalSpace G] : Model G → Prop :=
  fun m => m = ⟨G, inferInstance, inferInstance, fun g x _ z => g * x = z⟩

def vector (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] : Model (Option K) → Prop :=
  fun m => m = ⟨V, inferInstance, inferInstance, fun i x y z =>
    match i with
    | none => x + y = z
    | some a => a • x = z⟩

def covering (m : Model Empty) : Prop := DiscreteTopology m.F

variable {I E : Type} [TopologicalSpace E]

def Param {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :=
  Continuous f ∧ Function.Injective f ∧ IsOpenMap f

def Respects (r : Graphs I E) (m : Model I) {T : Type} (e : T × m.F → E) :=
  ∀ t i x y z, r i (e (t,x)) (e (t,y)) (e (t,z)) ↔ m.ops i x y z

def Trivial (A : Model I → Prop) (r : Graphs I E) {B : Type} [TopologicalSpace B]
    (p : E → B) :=
  ∀ b, ∃ (m : Model I) (_ : A m) (T : Type) (_ : TopologicalSpace T)
    (j : T → B) (e : T × m.F → E), Param j ∧ Param e ∧ b ∈ Set.range j ∧
    (∀ t x, p (e (t,x)) = j t) ∧
    (∀ t y, p y = j t → ∃ z, y = e (t,z)) ∧ Respects r m e

structure Bundle (E : Type) [TopologicalSpace E] (A : Model I → Prop) where
  B : Type
  top : TopologicalSpace B
  p : E → B
  quot : Topology.IsQuotientMap p
  r : Graphs I E
  support : ∀ i x y z, r i x y z → p x = p y ∧ p x = p z
  charts : Trivial A r p

instance {A : Model I → Prop} (P : Bundle E A) : TopologicalSpace P.B := P.top

structure Pattern (I E : Type) where
  same : E → E → Prop
  r : Graphs I E

def LocalForm (A : Model I → Prop) (d : Pattern I E) :=
  (∀ i x y z, d.r i x y z → d.same x y ∧ d.same x z) ∧
  ∀ a : E, ∃ (m : Model I) (_ : A m) (T : Type) (_ : TopologicalSpace T)
    (e : T × m.F → E), Param e ∧ a ∈ Set.range e ∧
    (∀ t x y, d.same (e (t,x)) y ↔ ∃ z, y = e (t,z)) ∧ Respects d.r m e

variable {A : Model I → Prop}

def invariantOf (P : Bundle E A) : Pattern I E := ⟨fun x y => P.p x = P.p y, P.r⟩

def Matches (r s : Graphs I E) (h : E ≃ₜ E) :=
  ∀ i x y z, r i x y z ↔ s i (h x) (h y) (h z)

def Iso (P Q : Bundle E A) :=
  ∃ (h : E ≃ₜ E) (k : P.B ≃ₜ Q.B), (∀ x, k (P.p x) = Q.p (h x)) ∧ Matches P.r Q.r h

def Conjugate (d c : Pattern I E) :=
  ∃ h : E ≃ₜ E, (∀ x y, d.same x y ↔ c.same (h x) (h y)) ∧ Matches d.r c.r h

def Classifies (E : Type) [TopologicalSpace E] (A : Model I → Prop) :=
  Set.range (invariantOf (E := E) (A := A)) = {d | LocalForm A d} ∧
  ∀ P Q : Bundle E A, Iso P Q ↔ Conjugate (invariantOf P) (invariantOf Q)

theorem main : ∀ (X : Type) [TopologicalSpace X],
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      Classifies X (principal G)) ∧
    (∀ (K V : Type) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
      [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsTopologicalAddGroup V]
      [ContinuousSMul K V], Classifies X (vector K V)) ∧
    Classifies X covering := by sorry

end OMA.S_mo_463245_c2
