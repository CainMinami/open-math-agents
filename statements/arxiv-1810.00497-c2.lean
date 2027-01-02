-- corrects: arxiv-1810.00497
import Mathlib

/-!
# IN-tuples of group actions by isometries are diagonal

Source: https://arxiv.org/abs/1810.00497 (Topology and topological sequence entropy)
Credit: @pankajarm, and the source authors Ľubomír Snoha, Xiangdong Ye and Ruifeng Zhang

The paper computes the supremum h* of sequence entropies through IN-tuples (h*(T) = log k for the
largest k with an IN-tuple of k distinct points) and asks which sets S(X) of values of h* occur for
group actions by homeomorphisms. This is a partial, background result in the IN-tuple language,
with IN-tuples of a group action defined as for maps but with finite sets J of group elements:
(1) for any group acting by isometries on a metric space, every IN-tuple has all coordinates
equal, so such actions have h* = 0; (2) for the trivial action of an infinite group every constant
tuple is an IN-tuple, so (1) is sharp there. The classification of S(X) for actions is not covered.
-/

namespace OMA.S_arxiv_1810_00497_c2

/-- An IN-tuple of an action: for all neighbourhoods `U i` of `x i` there are arbitrarily large
finite sets `J` of group elements on which every pattern is realized by one orbit. -/
def IsINTuple {G X : Type} [Group G] [MulAction G X] [TopologicalSpace X] {n : ℕ}
    (x : Fin n → X) : Prop :=
  ∀ U : Fin n → Set X, (∀ i, IsOpen (U i)) → (∀ i, x i ∈ U i) →
    ∀ k : ℕ, ∃ J : Finset G, k ≤ J.card ∧
      ∀ f : G → Fin n, ∃ y : X, ∀ g ∈ J, g • y ∈ U (f g)

theorem main :
    (∀ (G X : Type) [Group G] [MetricSpace X] [MulAction G X] (n : ℕ) (x : Fin n → X),
        (∀ g : G, Isometry (fun z : X => g • z)) →
        IsINTuple (G := G) x → ∀ i j, x i = x j) ∧
      (∀ (G X : Type) [Group G] [Infinite G] [TopologicalSpace X] [MulAction G X] (n : ℕ)
        (x : Fin n → X), (∀ (g : G) (z : X), g • z = z) →
        (∀ i j, x i = x j) → IsINTuple (G := G) x) := by
  sorry

end OMA.S_arxiv_1810_00497_c2
