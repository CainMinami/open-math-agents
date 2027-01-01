-- corrects: mo-302412
import Mathlib

/-!
# Fixed point sets with nonempty interior
https://mathoverflow.net/questions/302412

A finite conjugacy criterion. Every conjugate of H must contain at least one
member of a single finite family of conjugates of K with trivial intersection.
In particular, a nontrivial normal K can never have this property.
-/
namespace OMA.S_mo_302412_c2

theorem main : ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Infinite G] [CompactSpace G] [TopologicalSpace.SeparableSpace G] (H K : Subgroup G),
    IsClosed (H : Set G) → FaithfulSMul G (G ⧸ H) → IsClosed (K : Set G) → K ≠ ⊥ →
    ((interior {x : G ⧸ H | ∀ k ∈ K, k • x = x}).Nonempty ↔
      ∃ F : Finset G,
        (∀ a : G, ∃ g ∈ F, K.map (MulAut.conj g).toMonoidHom ≤
          H.map (MulAut.conj a).toMonoidHom) ∧
        (⨅ g ∈ F, K.map (MulAut.conj g).toMonoidHom) = ⊥) := by sorry

end OMA.S_mo_302412_c2
