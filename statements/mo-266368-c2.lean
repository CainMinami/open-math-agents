-- corrects: mo-266368
import Mathlib

/-!
Normal covering number and maximal cyclic subgroups, https://mathoverflow.net/questions/266368
Credit: @pankajarm
Background result: three basic facts about `γ_c(G)`, the number of conjugacy classes of maximal cyclic subgroups of a
finite group `G`.
(1) If `G` maps onto `H`, then `γ_c(H) ≤ γ_c(G)`. (2) If `G` is a finite `p`-group that is not cyclic, then
`p + 1 ≤ γ_c(G)`. (3) The bound in (2) is attained: `γ_c(C_p × C_p) = p + 1`.
The question asks for literature on `γ_c`; no reference is given here, and no formula for general groups.
-/

namespace OMA.S_mo_266368_c2

/-- The set of all conjugates of the subgroup `H`. -/
def conjClass {G : Type} [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  Set.range fun g : G => H.map (MulAut.conj g).toMonoidHom

/-- The set of maximal cyclic subgroups of `G`. -/
def maxCyclic (G : Type) [Group G] : Set (Subgroup G) :=
  {H | Maximal (fun K : Subgroup G => IsCyclic K) H}

/-- The number of conjugacy classes of maximal cyclic subgroups of `G`. -/
noncomputable def gammaC (G : Type) [Group G] : ℕ := (conjClass '' maxCyclic G).ncard

theorem main :
    (∀ (G H : Type) [Group G] [Group H] [Finite G] (f : G →* H), Function.Surjective f → gammaC H ≤ gammaC G) ∧
    (∀ (p : ℕ) (G : Type) [Group G] [Finite G], p.Prime → IsPGroup p G → ¬ IsCyclic G → p + 1 ≤ gammaC G) ∧
    (∀ p : ℕ, p.Prime → gammaC (Multiplicative (ZMod p × ZMod p)) = p + 1) := by sorry

end OMA.S_mo_266368_c2
