-- corrects: arxiv-2506.19675
import Mathlib

/-!
On the global breadth of finite groups with nontrivial partitions, https://arxiv.org/abs/2506.19675
(Seid Kassaw Muhie, Daniele Ettore Otera, Francesco G. Russo)
Question: for a finite group `G` let `B(G)` be the maximum of `|{x : x^k = 1}| / k` over the divisors `k` of `|G|`, and let
`𝓗` be the class of the finite `G` with `|G| ≤ B(G) (B(G) + 1)`. The paper states "the conjecture that all finite groups
with nontrivial partitions belong to `𝓗`".
Partial answer: the conjecture holds for the following family.
1. Let `H` be a proper nontrivial subgroup of a finite group `G` and `p` a prime with `g^p = 1` for every `g` outside `H`.
   Then `G` has a nontrivial partition with `H` as a member, and `G` belongs to `𝓗`.
2. In particular every dihedral group of order `2n`, `n ≥ 2`, belongs to `𝓗`.
Part 1 includes the groups of exponent `p` and order greater than `p`, and the Frobenius groups with a complement of
prime order.
Still open, and not settled here: groups with a nontrivial partition that have no such `H` and `p`, among them the
Frobenius groups with a complement of composite order (the paper itself treats `PSL(2, q)`, `PGL(2, q)` and `Sz(q)`).
Modelling: a partition is a set of proper nontrivial subgroups such that each `x ≠ 1` lies in exactly one of them. The
breadths are rational numbers, as in the parent, which proved only the single case `S₄`.
We did not check whether this case is in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2506_19675_c2

/-- The local breadth `|{x : x^k = 1}| / k`. -/
def localBreadth (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) : ℚ :=
  ((Finset.univ.filter (fun x : G => x ^ k = 1)).card : ℚ) / (k : ℚ)

/-- The global breadth `B(G)`, the maximum of the local breadths over the divisors of `|G|`. -/
def globalBreadth (G : Type) [Group G] [Fintype G] [DecidableEq G] : ℚ :=
  (Nat.divisors (Fintype.card G)).sup' (Nat.nonempty_divisors.mpr Fintype.card_ne_zero)
    (localBreadth G)

/-- Membership in the class `𝓗`. -/
def InClassH (G : Type) [Group G] [Fintype G] [DecidableEq G] : Prop :=
  (Fintype.card G : ℚ) ≤ globalBreadth G * (globalBreadth G + 1)

/-- `P` is a nontrivial partition of the group `G`. -/
def IsNontrivialPartition {G : Type} [Group G] (P : Set (Subgroup G)) : Prop :=
  (∀ K ∈ P, K ≠ ⊥ ∧ K ≠ ⊤) ∧ ∀ x : G, x ≠ 1 → ∃! K : Subgroup G, K ∈ P ∧ x ∈ K

theorem main :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (p : ℕ) (H : Subgroup G),
      p.Prime → H ≠ ⊥ → H ≠ ⊤ → (∀ g : G, g ∉ H → g ^ p = 1) →
        (∃ P : Set (Subgroup G), IsNontrivialPartition P ∧ H ∈ P) ∧ InClassH G) ∧
    (∀ (n : ℕ) [NeZero n], 2 ≤ n → InClassH (DihedralGroup n)) := by sorry

end OMA.S_arxiv_2506_19675_c2
