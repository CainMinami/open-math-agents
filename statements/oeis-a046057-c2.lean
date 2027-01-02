-- corrects: oeis-a046057
import Mathlib

/-!
# A046057: infinitely many numbers n are the number of groups of some order

Source: https://oeis.org/A046057
Credit: @pankajarm

## The entry

Name: Smallest order m > 0 for which there are n nonisomorphic finite groups of order m, or 0 if no such order exists.
Offset 1, data 1, 4, 75, 28, 8, 42, ... The first comment says

> R. Keith Dennis conjectures that there are no 0's in this sequence. See A053403 for details.

## What is stated

This is a PARTIAL result towards the conjecture. `gnu m` is the number of isomorphism classes of group structures on a
set with m elements (A000001), and `a n` is the least m > 0 with gnu m = n, or 0 if there is none (in Lean the infimum of the
empty set of natural numbers is 0, which is the convention of the entry). `main` has three clauses.

1. a(n) is not 0 for infinitely many n. In other words, infinitely many n are the exact number of groups of some order.
2. a(1) = 1 and a(2) = 4, the first two terms of the data, proved from the definition.
3. For every prime p and every k there are at least k/2 + 1 (rounded down) groups of order p^k. This is the
   reason for clause 1.

Not covered: the conjecture, that a(n) is not 0 for every n at least 1. It stays open. Clause 1 does not say which n
occur, apart from n = 1 and n = 2.

## How it is settled

For i from 0 to k/2 the product of cyclic groups of orders p^i and p^(k-i) has order p^k and exponent p^(k-i), so these groups
are pairwise not isomorphic. Hence gnu takes arbitrarily large (finite) values, so it takes infinitely many values, each a value n with
a(n) not 0. For a(2), the orders 1, 2, 3 have one group each, and a group of order 4 is cyclic or the Klein four-group.

## Earlier work

In the parent statement the two multiplications given to the isomorphism relation were both resolved by Lean to the built-in
multiplication of `Fin m`, so any two group structures counted as isomorphic and the count was at most 1. Its accepted
disproof uses this. Reported in review issues 225765 (LautaroPetaccio) and 335334 (drdedge); asieke
proposed the repair used here, passing `G.toMul` and `H.toMul`, in pull request 173227. The facts proved here are
elementary and well known. Much better lower bounds for the number of p-groups exist (G. Higman, C. C. Sims), and tables of
Conway, Dietrich and O'Brien give a(n) for many n.
-/

namespace OMA.S_oeis_a046057_c2

/-- Two group structures on `Fin m` are isomorphic. The multiplications of `G` and `H` are passed explicitly. -/
def IsoRel (m : ℕ) (G H : Group (Fin m)) : Prop :=
  Nonempty (@MulEquiv (Fin m) (Fin m) G.toMul H.toMul)

/-- The number of groups of order `m` up to isomorphism (A000001). -/
noncomputable def gnu (m : ℕ) : ℕ := Nat.card (Quot (IsoRel m))

/-- A046057: the least order `m > 0` with exactly `n` groups up to isomorphism, or 0 if there is none. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ gnu m = n}

theorem main :
    {n : ℕ | 1 ≤ n ∧ a n ≠ 0}.Infinite ∧
    (a 1 = 1 ∧ a 2 = 4) ∧
    (∀ p k : ℕ, p.Prime → k / 2 + 1 ≤ gnu (p ^ k)) := by
  sorry

end OMA.S_oeis_a046057_c2
