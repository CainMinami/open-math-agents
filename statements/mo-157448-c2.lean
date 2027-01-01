-- corrects: mo-157448
import Mathlib

/-!
# Subgroups with minimal centralizers
https://mathoverflow.net/questions/157448/subgroups-with-minimal-centralizers

Λ(G) is the intersection of the kernels of the transitive permutation
representations whose G-sets admit only constant equivariant maps to
the conjugation G-set. Equivalently, these G-sets have no nontrivial
conjugacy class as a quotient.
-/

namespace OMA.S_mo_157448_c2

theorem main : ∀ (G : Type) [Group G],
    (⨅ H : {H : Subgroup G // Subgroup.centralizer (H : Set G) = Subgroup.center G},
      H.val) =
    ⨅ (X : Type) (_ : MulAction G X) (_ : MulAction.IsPretransitive G X)
      (_ : ∀ f : X → G, (∀ (g : G) (x : X), f (g • x) = g * f x * g⁻¹) →
        ∀ x y, f x = f y), (MulAction.toPermHom G X).ker := by sorry

end OMA.S_mo_157448_c2
