-- corrects: mo-369074
import Mathlib

/-!
MathOverflow 369074. A finite interpolation criterion for compact T₀ spaces.

For each closed connected F, prescribe a closed point of X in F on each
member of a finite disjoint family of closed sets in any normal space Y.
All prescriptions must extend simultaneously to a continuous map into F.
Only closed points are tested, even when F contains nonclosed points.
-/

namespace OMA.S_mo_369074_c2

open Set

theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T0Space X],
    (∀ F : Set X, IsClosed F → IsConnected F → IsPathConnected F) ↔
    (∀ F : Set X, IsClosed F → IsConnected F →
      ∀ (Y : Type) [TopologicalSpace Y] [NormalSpace Y]
        (ι : Type) [Fintype ι] (A : ι → Set Y) (p : ι → X),
        (∀ i, IsClosed (A i)) → Pairwise (fun i j => Disjoint (A i) (A j)) →
        (∀ i, p i ∈ F ∧ IsClosed ({p i} : Set X)) →
        ∃ g : C(Y, X), (∀ y, g y ∈ F) ∧ ∀ i, ∀ y ∈ A i, g y = p i) := by sorry

end OMA.S_mo_369074_c2
