-- corrects: arxiv-1801.09117
import Mathlib

/-!
# Starostin's class of groups with soluble involution centralizers: subgroups and direct products

Source: https://arxiv.org/abs/1801.09117
Credit: @pankajarm; the problem is Starostin's, as quoted by Kivanc Ersoy and Ipek Tuvay in the source.

Starostin asked for a description of all finite groups in which the centralizer of every involution
is soluble. This is a partial answer: it proves two structural facts about that class. The class is
closed under taking subgroups. A direct product `G × H` of two finite groups of even order lies in
the class exactly when both `G` and `H` are soluble (the centralizer of `(1, b)` for an involution
`b` of `H` contains a copy of `G`). So non-soluble members of the class are not direct products of
two groups of even order. The classification itself, and the withdrawn Theorem 1.4 of the source,
are not covered.
-/

namespace OMA.S_arxiv_1801_09117_c2

/-- Every involution `y` of `G` (element of order 2) has a soluble centralizer. -/
def SolubleInvolutionCentralizers (G : Type) [Group G] : Prop :=
  ∀ y : G, orderOf y = 2 → Group.IsSolvable (Subgroup.centralizer ({y} : Set G))

theorem main :
    (∀ (G : Type) [Group G] (H : Subgroup G),
      SolubleInvolutionCentralizers G → SolubleInvolutionCentralizers H) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      Even (Nat.card G) → Even (Nat.card H) →
      (SolubleInvolutionCentralizers (G × H) ↔ Group.IsSolvable G ∧ Group.IsSolvable H)) := by
  sorry

end OMA.S_arxiv_1801_09117_c2
