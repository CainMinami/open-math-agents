-- corrects: mo-467259
import Mathlib

/-!
# Counting subgroup classes and maximal decomposition group classes

Source: https://mathoverflow.net/questions/467259 (Questions 1 and 2).

For order n, count the whole group separately and allow proper subgroups
generating sets of fewer than floor(log₂ n) nonidentity elements. This gives
a quasipolynomial bound, strictly below 2^(n-1) for n ≥ 3.

For Question 1 we omit cyclic subgroups properly inside another cyclic subgroup.
For Question 2 the result holds for every action, including the action of
Gal(L/K) on all places of L for any finite Galois extension of global fields.
The stabilizers in that action are precisely the decomposition groups.
No finiteness of the set of places is required.
-/

open scoped Pointwise

namespace OMA.S_mo_467259_c2

def bound (n : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (Nat.log 2 n), Nat.choose (n - 1) k

variable (G : Type) [Group G]

def classes (S : Set (Subgroup G)) :
    Set (MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) :=
  Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)) '' S

def counted : Set (Subgroup G) :=
  {H | ¬ ∃ K : Subgroup G, IsCyclic H ∧ IsCyclic K ∧ H < K}

def maximalStabilizers (X : Type) [MulAction G X] : Set (Subgroup G) :=
  {H | (∃ w : X, H = MulAction.stabilizer G w) ∧
    ∀ v : X, ¬ H < MulAction.stabilizer G v}

theorem main : ∀ (G : Type) [Group G] [Fintype G],
    Nat.card (classes G (counted G)) ≤ bound (Fintype.card G) ∧
    ∀ (X : Type) [MulAction G X],
      Nat.card (classes G (maximalStabilizers G X)) ≤ bound (Fintype.card G) := by
  sorry

end OMA.S_mo_467259_c2
