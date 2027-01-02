-- corrects: mo-316434
import Mathlib

/-!
Cyclic and prime factorizations of finite groups, https://mathoverflow.net/questions/316434
Credit: @Harry-Jing

The source (Taras Banakh) calls a tuple (A_1, ..., A_n) of subsets of a finite group G a
factorization if G = A_1 ... A_n and |A_1| ... |A_n| = |G|; it is minimal if every |A_i| is prime
or 4, prime if every |A_i| is prime, cyclic if every A_i is {a_i^k : 0 <= k < |A_i|} for some a_i
in A_i. It asks for the status of Problem P (has every finite group a prime factorization?) and of
Problem C (has every finite group a cyclic factorization?), next to the known open Problem M
(minimal factorization), whether a counterexample to C is known, what the role of 4 is, and whether
some group is known to have a minimal but no prime or cyclic factorization.

This edition is a PARTIAL answer (kind B): it states exactly the part of the status that the thread
settles, namely the comment of Colin Reid
(https://mathoverflow.net/questions/316434#comment789753_316434), accepted by the asker: for each of
Problems M, P, C the class of finite groups having such a factorization is closed under extensions,
hence such factorizations exist for all finite solvable groups, so that Problems M, P, C are
questions about nonabelian finite simple groups. (The solvable case is also quoted in the question
from Theorem 2.1 of the thesis of Singhi.) Precisely, `main` says, for every finite group G:
(1) if N is a normal subgroup of G and both N and G/N have a minimal (respectively prime,
respectively cyclic) factorization, then so has G;
(2) if G is solvable then G has a factorization all of whose factors are cyclic sets of prime
cardinality, which is at once a cyclic, a prime and a minimal factorization.

The earlier statement formalized only the remark, called easy in the question, that a cyclic set is
a product of cyclic sets of prime size; it said nothing about factorizations of groups.

NOT covered: Problems P and C (and M) for non-solvable groups, that is for nonabelian finite simple
groups, which the thread leaves open; whether a counterexample to Problem C exists; the role of the
number 4; whether some group has a minimal but no prime or cyclic factorization.

Conventions: subsets are terms of `Set G` with the pointwise product, cardinalities are `Set.ncard`
and `Nat.card` (all sets are finite since G is finite); a tuple is a `List`, its product is
`List.prod` (the order of the factors is the order of the list), and the empty tuple, with product
the set containing only 1, is allowed (it is the factorization of the trivial group). An extension
is given by a normal subgroup N of G, with the subgroup N and the quotient G/N as groups.
-/

namespace OMA.S_mo_316434_c2

open Pointwise

/-- The tuple `L = (A_1, ..., A_n)` of subsets of the group `G` is a factorization of `G`:
`G = A_1 ⋯ A_n` and `|A_1| ⋯ |A_n| = |G|`. -/
def IsFactorization {G : Type*} [Group G] (L : List (Set G)) : Prop :=
  L.prod = Set.univ ∧ (L.map Set.ncard).prod = Nat.card G

/-- The set `A` is cyclic in the sense of the source: `A = {a^k : 0 ≤ k < |A|}` for some
`a ∈ A`. -/
def IsCyclicSet {G : Type*} [Group G] (A : Set G) : Prop :=
  ∃ a ∈ A, A = {x : G | ∃ k : ℕ, k < A.ncard ∧ x = a ^ k}

/-- `G` has a minimal factorization: one in which every factor has prime cardinality or
cardinality 4 (Problem M). -/
def HasMinimalFactorization (G : Type*) [Group G] : Prop :=
  ∃ L : List (Set G), IsFactorization L ∧ ∀ A ∈ L, A.ncard.Prime ∨ A.ncard = 4

/-- `G` has a prime factorization: one in which every factor has prime cardinality
(Problem P). -/
def HasPrimeFactorization (G : Type*) [Group G] : Prop :=
  ∃ L : List (Set G), IsFactorization L ∧ ∀ A ∈ L, A.ncard.Prime

/-- `G` has a cyclic factorization: one in which every factor is a cyclic set (Problem C). -/
def HasCyclicFactorization (G : Type*) [Group G] : Prop :=
  ∃ L : List (Set G), IsFactorization L ∧ ∀ A ∈ L, IsCyclicSet A

theorem main : ∀ (G : Type) [Group G] [Finite G],
    (∀ (N : Subgroup G) [N.Normal],
      (HasMinimalFactorization N → HasMinimalFactorization (G ⧸ N) →
        HasMinimalFactorization G) ∧
      (HasPrimeFactorization N → HasPrimeFactorization (G ⧸ N) → HasPrimeFactorization G) ∧
      (HasCyclicFactorization N → HasCyclicFactorization (G ⧸ N) →
        HasCyclicFactorization G)) ∧
    (Group.IsSolvable G →
      ∃ L : List (Set G), IsFactorization L ∧ ∀ A ∈ L, IsCyclicSet A ∧ A.ncard.Prime) := by
  sorry

end OMA.S_mo_316434_c2
