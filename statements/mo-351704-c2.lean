-- corrects: mo-351704
import Mathlib

/-!
Which finite solvable groups have solvable automorphism groups?, https://mathoverflow.net/questions/351704
Credit: @pankajarm
For a group `G` (finite or not) with a characteristic subgroup `N` it is proved that: (1) the automorphisms that are
trivial on `N` and on `G / N` commute with each other, so `Aut G` is solvable when `Aut N` and `Aut (G / N)` are; (2) if
`N` contains its own centralizer, `Aut G` is solvable as soon as `Aut N` is; (3) `Aut G` is solvable when `N` and
`G / N` are both cyclic. In the other direction, (4) for a nontrivial group `H` and `n ≥ 5` the group `Aut (H^n)` is not
solvable. Step (2) is the reduction in Geoff Robinson's question; he applies it to the Fitting subgroup of a finite
solvable group, and the fact that this subgroup contains its centralizer is not proved here.
This is a partial answer: sufficient conditions and a family of counterexamples, not a description of all such groups.
-/

namespace OMA.S_mo_351704_c2

theorem main :
    (∀ (G : Type) [Group G] (N : Subgroup G) [N.Characteristic],
      (∀ α β : MulAut G, (∀ x ∈ N, α x = x) → (∀ g, g⁻¹ * α g ∈ N) →
        (∀ x ∈ N, β x = x) → (∀ g, g⁻¹ * β g ∈ N) → α * β = β * α) ∧
      (Group.IsSolvable (MulAut N) → Group.IsSolvable (MulAut (G ⧸ N)) → Group.IsSolvable (MulAut G)) ∧
      (Subgroup.centralizer (N : Set G) ≤ N → Group.IsSolvable (MulAut N) → Group.IsSolvable (MulAut G)) ∧
      (IsCyclic N → IsCyclic (G ⧸ N) → Group.IsSolvable (MulAut G))) ∧
    (∀ (H : Type) [Group H] [Nontrivial H] (n : ℕ), 5 ≤ n →
      ¬ Group.IsSolvable (MulAut (Fin n → H))) := by sorry

end OMA.S_mo_351704_c2
