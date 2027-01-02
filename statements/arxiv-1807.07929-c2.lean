-- corrects: arxiv-1807.07929
import Mathlib

/-!
# Discrete subgroups meet compact sets in finite sets (background for p-torsion in lattices)

Source: https://arxiv.org/abs/1807.07929
Credit: @pankajarm; the source is by Inna Capdeboscq, Katerina Hristova and Dmitriy Rumynin.

The source asks whether a cocompact lattice in the Caprace-Remy-Ronan completion of a rank 2
Kac-Moody group over a finite field of characteristic p can contain elements of order p.
Background result, not the question: for any Hausdorff topological group G and any discrete
subgroup Γ (in particular any lattice), Γ meets every compact subset K of G in a finite set, and
every element of Γ that lies in a compact subgroup H of G (such as a vertex stabiliser in the
building) has finite order; Γ ∩ H is a finite subgroup. This is the finiteness step used in the
torsion analysis of lattices. Whether order p elements occur is not covered.
-/

namespace OMA.S_arxiv_1807_07929_c2

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (Γ : Subgroup G), DiscreteTopology Γ →
      (∀ K : Set G, IsCompact K → ((Γ : Set G) ∩ K).Finite) ∧
      (∀ H : Subgroup G, IsCompact (H : Set G) →
        Finite (Γ ⊓ H : Subgroup G) ∧ ∀ g ∈ Γ ⊓ H, IsOfFinOrder g) := by
  sorry

end OMA.S_arxiv_1807_07929_c2
