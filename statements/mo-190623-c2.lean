-- corrects: mo-190623
import Mathlib

/-!
# Classification of Polish spaces with extension properties

https://mathoverflow.net/questions/190623 (both updates).
The examples of initial spaces presume nonempty targets. We give both this
classification and the literal version allowing the empty target.
-/

namespace OMA.S_mo_190623_c2

def Extends (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∀ A : Set X, IsClosed A → ∀ f : C(A, Y), ∃ g : C(X, Y), ∀ a : A, g a = f a

def AbsoluteRetract (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [PolishSpace Z] (i : Y → Z),
    Topology.IsClosedEmbedding i → ∃ r : C(Z, Y), Function.LeftInverse r i

def ZeroDimensional (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U

theorem main :
    (∀ (Y : Type) [TopologicalSpace Y] [PolishSpace Y],
      (∀ (X : Type) [TopologicalSpace X] [PolishSpace X], Extends X Y) ↔ AbsoluteRetract Y) ∧
    (∀ (X : Type) [TopologicalSpace X] [PolishSpace X],
      (∀ (Y : Type) [TopologicalSpace Y] [PolishSpace Y] [Nonempty Y], Extends X Y) ↔
        ZeroDimensional X) ∧
    (∀ (X : Type) [TopologicalSpace X] [PolishSpace X],
      (∀ (Y : Type) [TopologicalSpace Y] [PolishSpace Y], Extends X Y) ↔ IsEmpty X) := by
  sorry

end OMA.S_mo_190623_c2
