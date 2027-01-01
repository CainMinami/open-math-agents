-- corrects: mo-198072
import Mathlib

/-!
# Generalization of groups with non-connected prime graph
https://mathoverflow.net/questions/198072

The question asks for structural information. We give restrictions on the
nilpotent subgroups and on the normal subgroup lattice. In particular, when
both parts occur outside the center, the nilpotent residual escapes the
hypercenter even inside the intersection of any two normal subgroups
witnessing the respective parts. For nilpotent G the first restriction
with H = G also suffices for the original hypothesis.
-/
namespace OMA.S_mo_198072_c2

open Subgroup

/-- A part occurs in H if H contains an element of that order outside Z(G). -/
def occurs {G : Type} [Group G] (H : Subgroup G) (π : Set ℕ) : Prop :=
  ∃ x : G, x ∈ H ∧ x ∉ center G ∧ orderOf x ∈ π

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (_ : ∃ a b : G, ¬ Commute a b)
      (π₁ π₂ : Set ℕ), Disjoint π₁ π₂ →
      π₁ ∪ π₂ = {p | Nat.Prime p ∧ p ∣ Nat.card G} →
      (∀ a b : G, a ∉ center G → b ∉ center G →
        orderOf a ∈ π₁ → orderOf b ∈ π₂ → ¬ Commute a b) →
      (∀ H : Subgroup G, Group.IsNilpotent H → ¬ (occurs H π₁ ∧ occurs H π₂)) ∧
      (∀ H K : Subgroup G, H.Normal → K.Normal → occurs H π₁ → occurs K π₂ →
        ∃ x : G, x ∈ H ⊓ K ∧ (∀ n : ℕ, x ∉ Subgroup.upperCentralSeries G n) ∧
          ∀ (Q : Type) [Group Q] [Group.IsNilpotent Q] (f : G →* Q), f x = 1) := by
  sorry

end OMA.S_mo_198072_c2
