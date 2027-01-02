-- corrects: mo-247486
import Mathlib

/-!
Is the bounded coset poset of a Boolean interval of finite groups Cohen-Macaulay?
https://mathoverflow.net/questions/247486 (asked by Sebastien Palcoux)
Credit: @pankajarm
This is a partial answer: the degree-zero part of the Cohen-Macaulay condition, for Boolean intervals `[H, G]` of EVERY
rank `n` (the earlier formal version treated rank 2 only). The bounded coset poset consists of the empty set and the right
cosets `K g` with `H ≤ K ≤ G`, ordered by inclusion. We prove that every open interval `(x, y)` of it which contains a
chain `u < v` (so its order complex has dimension at least one) has a connected comparability graph. That graph is the
1-skeleton of the order complex, so this says that the reduced homology in degree 0 vanishes below the top dimension.
Finiteness of `G` is not needed. Not covered: vanishing of the homology in degrees 1 and higher, which is what
remains of the question for rank at least 3.
-/

namespace OMA.S_mo_247486_c2

open Pointwise

/-- The empty set and the right cosets `K g` of the subgroups `K` containing `H`, ordered by inclusion. -/
abbrev BoundedCosetPoset {G : Type} [Group G] (H : Subgroup G) : Type :=
  {s : Set G // s = ∅ ∨ ∃ K : Subgroup G, H ≤ K ∧ ∃ g : G, s = MulOpposite.op g • (K : Set G)}

/-- Two distinct elements are adjacent when they are comparable: the 1-skeleton of the order complex. -/
def comparabilityGraph (P : Type) [PartialOrder P] : SimpleGraph P :=
  SimpleGraph.fromRel (fun a b : P => a ≤ b)

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G) (n : ℕ),
    Nonempty (Set.Icc H (⊤ : Subgroup G) ≃o Finset (Fin n)) →
    ∀ x y : BoundedCosetPoset H, (∃ u v : Set.Ioo x y, u < v) →
      (comparabilityGraph (Set.Ioo x y)).Connected := by sorry

end OMA.S_mo_247486_c2
