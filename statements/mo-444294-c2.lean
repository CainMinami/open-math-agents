-- corrects: mo-444294
import Mathlib

/-!
Poset defined on pairs of subgroups, https://mathoverflow.net/questions/444294
Credit: @pankajarm
For the question's relation `(H, N) ≤ (H', N')` (that is `N' ≤ N` and `H ⊆ N H'`, with `N` normal in `H`) two heuristics of
the question are tested. (1) If `(H, N) ≤ (H', N')` then `H / N` is a quotient of a subgroup of `H' / N'`; (2) but it need
not embed in `H' / N'`, as `G = ℤ` shows, so the expected "`H / N ⊂ H' / N'`" fails in general. (3) In the permutation
group of a set `S` let `A ⊆ S` have the pair (permutations preserving `A`, permutations fixing `A` pointwise). The question
says that the pair of `A` is below the pair of `B` iff `A ⊆ B`; this is not quite right: it holds iff `A ⊆ B`, or `A = {a}`
and `B = S \ {a}` for some point `a`.
This is a partial answer: it clarifies the relation and its motivation; whether the poset has a name or was studied
before is not addressed. The structure `NPair` and the relation `rel` follow the parent statement by @zarnab222-dev, which
states that `rel` is a partial order.
-/

namespace OMA.S_mo_444294_c2

open Pointwise

/-- A pair `(H, N)` of subgroups of `G` with `N` a normal subgroup of `H`. -/
structure NPair (G : Type) [Group G] where
  H : Subgroup G
  N : Subgroup G
  le : N ≤ H
  normal : (N.subgroupOf H).Normal

/-- `(H, N) ≤ (H', N')` iff `N' ≤ N` and `H ⊆ N H'`. -/
def rel {G : Type} [Group G] (x y : NPair G) : Prop :=
  y.N ≤ x.N ∧ ∀ h ∈ x.H, ∃ n ∈ x.N, ∃ h' ∈ y.H, h = n * h'

instance {G : Type} [Group G] (x : NPair G) : (x.N.subgroupOf x.H).Normal := x.normal

/-- The internal symmetry group `H / N` of a pair. -/
abbrev Inner {G : Type} [Group G] (x : NPair G) : Type := x.H ⧸ x.N.subgroupOf x.H

/-- `x` is the pair of `A ⊆ S`: its setwise stabilizer and its pointwise stabilizer in the permutations of `S`. -/
def IsPairOf {S : Type} (A : Set S) (x : NPair (Equiv.Perm S)) : Prop :=
  x.H = MulAction.stabilizer (Equiv.Perm S) A ∧ x.N = fixingSubgroup (Equiv.Perm S) A

theorem main :
    (∀ (G : Type) [Group G] (x y : NPair G), rel x y →
      ∃ (K : Subgroup (Inner y)) (f : K →* Inner x), Function.Surjective f) ∧
    (∃ x y : NPair (Multiplicative ℤ), rel x y ∧ ¬ ∃ f : Inner x →* Inner y, Function.Injective f) ∧
    (∀ (S : Type) (A : Set S), ∃ x, IsPairOf A x) ∧
    (∀ (S : Type) (A B : Set S) (x y : NPair (Equiv.Perm S)), IsPairOf A x → IsPairOf B y →
      (rel x y ↔ A ⊆ B ∨ ∃ a, A = {a} ∧ B = {a}ᶜ)) := by sorry

end OMA.S_mo_444294_c2
