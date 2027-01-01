-- corrects: mo-414413
import Mathlib

/-!
MathOverflow 414413, Subgroup complemented by a double coset of a non-maximal subgroup.

The name for (*) is 2-by-block-transitivity, as in Colin D. Reid,
"Multiple transitivity except for a system of imprimitivity", arXiv:2211.06848,
Lemma 2.1. Points are left K-cosets and blocks are the fibres over left H-cosets.
The strict inclusions ensure multiple blocks and multiple points per block.
We also identify the block-faithful case singled out in the question.
-/

namespace OMA.S_mo_414413_c2

def block {G : Type} [Group G] {K H : Subgroup G} (i : K ≤ H) :
    G ⧸ K → G ⧸ H :=
  Quotient.lift (fun x : G => (x : G ⧸ H)) (by
    intro x y h
    exact QuotientGroup.eq.mpr (i (QuotientGroup.eq.mp (Quotient.sound h : (x : G ⧸ K) = y))))

def TwoByBlockTransitive {G : Type} [Group G] {K H : Subgroup G} (i : K ≤ H) : Prop :=
  ∀ a b c d : G ⧸ K, block i a ≠ block i b → block i c ≠ block i d →
    ∃ t : G, t • a = c ∧ t • b = d

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G) (_ : H < ⊤) (h : K < H),
    ((∀ g : G, g ∉ H → ∀ x : G, x ∈ H ∨ ∃ u ∈ K, ∃ v ∈ K, x = u * g * v) ↔
      TwoByBlockTransitive h.le) ∧
    ((∃ g : G, g ∉ H ∧ ∀ x : G, x ∈ H ∨ ∃ u ∈ K, ∃ v ∈ K, x = u * g * v) ↔
      TwoByBlockTransitive h.le) ∧
    (H.normalCore = ⊥ ↔ FaithfulSMul G (G ⧸ H)) := by sorry

end OMA.S_mo_414413_c2
