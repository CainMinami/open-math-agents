-- corrects: mo-347793
import Mathlib

/-!
Hypergraphs with only disjoint perfect matchings, https://mathoverflow.net/questions/347793
Credit: @pankajarm
This is a partial answer: two bounds on M(n, r), the largest number of perfect matchings of an
r-uniform hypergraph on n vertices whose perfect matchings are pairwise edge-disjoint (the same as
"every hyperedge lies in at most one perfect matching"). The vertex set is any type with n elements.
(1) For n ≥ 1, M(n, r) ≤ C(n-1, r-1): distinct perfect matchings use distinct edges through a fixed vertex.
(2) For every prime p, M(p², p) ≥ p + 1: the lines of the affine plane over ZMod p form a p-uniform
hypergraph whose perfect matchings are exactly its p + 1 parallel classes.
The exact value of M(n, r) for n/r ≥ 3 is not covered.
-/

namespace OMA.S_mo_347793_c2

/-- `S` is a perfect matching of `H`: pairwise disjoint hyperedges of `H` covering every vertex. -/
def IsPM {V : Type} [DecidableEq V] [Fintype V] (H S : Finset (Finset V)) : Prop :=
  S ⊆ H ∧ (S : Set (Finset V)).PairwiseDisjoint id ∧ S.sup id = Finset.univ

/-- `H` is `r`-uniform and any two distinct perfect matchings of `H` share no hyperedge. -/
def OnlyDisjointPM {V : Type} [DecidableEq V] [Fintype V] (r : ℕ) (H : Finset (Finset V)) :
    Prop :=
  (∀ e ∈ H, e.card = r) ∧
    ∀ S T : Finset (Finset V), IsPM H S → IsPM H T → S ≠ T → Disjoint S T

open Classical in
/-- The number of perfect matchings of `H`. -/
noncomputable def pmCount {V : Type} [DecidableEq V] [Fintype V] (H : Finset (Finset V)) : ℕ :=
  ((H.powerset).filter (fun S => IsPM H S)).card

/-- Some `r`-uniform hypergraph on an `n`-element vertex set with only disjoint perfect matchings
has exactly `m` perfect matchings. -/
def Attained (n r m : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = n ∧
    ∃ H : Finset (Finset V), OnlyDisjointPM r H ∧ pmCount H = m

theorem main :
    (∀ n r m : ℕ, 1 ≤ n → Attained n r m → m ≤ Nat.choose (n - 1) (r - 1)) ∧
    (∀ p : ℕ, p.Prime → Attained (p * p) p (p + 1)) := by sorry

end OMA.S_mo_347793_c2
