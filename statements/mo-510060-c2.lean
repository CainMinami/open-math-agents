-- corrects: mo-510060
import Mathlib

/-!
MathOverflow 510060. Take G to be the identity component of the isometry
group acting on the manifold X. Only properness and continuity are needed.
Fix any base point. Search among compact sets through it whose ambient
symmetries move it to every point of the set. Discard a set if it admits
a strictly larger such extension retaining all its ambient symmetries.
The surviving sets give exactly the possible answers, allowing for the
noncanonical choice of maximal compact subgroup.
-/
namespace OMA.S_mo_510060_c2
open Set
variable (G : Type) {X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

def candidate (x : X) (C : Set X) : Prop :=
  IsCompact C ∧ x ∈ C ∧ ∀ y ∈ C, ∃ g : G, (∀ z, g • z ∈ C ↔ z ∈ C) ∧ g • x = y

def selected (x : X) (C : Set X) : Prop :=
  candidate G x C ∧ ∀ D : Set X, candidate G x D → C ⊆ D →
    (∀ g : G, (∀ z, g • z ∈ C ↔ z ∈ C) → ∀ z, g • z ∈ D ↔ z ∈ D) → D = C

theorem main : ∀ (H Y : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [ConnectedSpace H] [T2Space H] [TopologicalSpace Y] [T2Space Y]
    [MulAction H Y] [ContinuousSMul H Y] [ProperSMul H Y]
    (x : Y) (K : Subgroup H),
    (IsCompact (K : Set H) ∧
      ∀ L : Subgroup H, K ≤ L → IsCompact (L : Set H) → L = K) ↔
    ∃ C : Set Y, selected H x C ∧ ∀ g : H, g ∈ K ↔ ∀ z, g • z ∈ C ↔ z ∈ C := by sorry

end OMA.S_mo_510060_c2
