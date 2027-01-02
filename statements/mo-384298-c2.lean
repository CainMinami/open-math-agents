-- corrects: mo-384298
import Mathlib

/-!
Is there a finite depth irreducible subfactor of prime index and not group-subgroup?
https://mathoverflow.net/questions/384298 (asked by Sebastien Palcoux)
Credit: @pankajarm

Background result on the group-subgroup side, not an answer to the question. By the post, the maximal
group-subgroup subfactors of index `p` correspond, up to duality, to core-free inclusions `H ⊂ G` of finite
groups with `|G : H| = p`. Proved here, for prime `p` and `G` solvable: `G` is a semidirect product of a
normal subgroup `N` of order `p` and `H`; `H` acts faithfully on `N` by conjugation; `H` is cyclic of order
dividing `p - 1`. Conversely every divisor `d` of `p - 1` occurs as `|H|`. So these are exactly the orders
that a new prime index example has to be compared with in the solvable case. The theorem is about groups
only: non-solvable `G` and the existence of a subfactor outside this list stay open here. The structure
of solvable groups of prime degree goes back to Galois.
-/

namespace OMA.S_mo_384298_c2

/-- `H ⊂ G` is a core-free inclusion of index `p`. -/
def CoreFreeOfIndex {G : Type} [Group G] (H : Subgroup G) (p : ℕ) : Prop :=
  H.index = p ∧ H.normalCore = ⊥

theorem main : ∀ p : ℕ, p.Prime →
    (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), Group.IsSolvable G → CoreFreeOfIndex H p →
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ∧ N.IsComplement' H ∧
        ∀ h ∈ H, (∀ n ∈ N, h * n * h⁻¹ = n) → h = 1) ∧
      IsCyclic H ∧ Nat.card H ∣ p - 1) ∧
    (∀ d : ℕ, d ∣ p - 1 → ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      Group.IsSolvable G ∧ CoreFreeOfIndex H p ∧ Nat.card H = d) := by sorry

end OMA.S_mo_384298_c2
