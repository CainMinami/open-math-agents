-- corrects: oeis-a066534
import Mathlib

/-!
# OEIS A066534: walks in the Hasse diagram of a Boolean algebra

Source: https://oeis.org/A066534
Credit: @sntntHb (the parent statement `oeis-a066534`, whose recurrence is kept below)

A066534: "Total number of walks with length > 0 in the Hasse diagram of a Boolean algebra of
order n" (offset 0: 0, 1, 6, 30, 152, 840, 5232, ...). OEIS gives
`a(n) = Sum_{k=0..n-1} (n!/k!) * 2^k`, and R. J. Mathar conjectured (Dec 04 2012)
`a(n) + (-n-4)*a(n-1) + 4*n*a(n-2) + 4*(-n+2)*a(n-3) = 0`.

Scope: the parent defines `a n` by the formula and states only Mathar's recurrence. It omits the
clause that names the sequence: that `a n` counts the walks of positive length in the Hasse
diagram. The last conjunct of `main` supplies it.

Conventions. The Boolean algebra of order `n` is `Finset (Fin n)` ordered by inclusion. Its Hasse
diagram has an edge from `A` to `B` when `B` covers `A` (`A ⋖ B`, that is `B = A ∪ {x}` with
`x ∉ A`); a walk follows the edges upward, as in the %C line of Ross La Haye (Nov 19 2007):
elements are added one at a time and the order of addition matters. A walk is the list of the
sets it visits, so its length is the list length minus one, and "length > 0" means at least two
entries. For `n = 0` there are no walks of positive length and `a 0 = 0`.

Earlier work: the parent proof of the recurrence (upstream `proofs/oeis-a066534.lean`) is reused
for the first conjunct.
-/

namespace OMA.S_oeis_a066534_c2

open Finset

/-- `a(n) = Sum_{k=0..n-1} (n!/k!) * 2^k`, as in the parent. -/
def a (n : ℕ) : ℕ := ∑ k ∈ range n, n.factorial / k.factorial * 2 ^ k

/-- Walks of positive length in the Hasse diagram of the Boolean algebra of order `n`: lists of
at least two subsets of `Fin n` in which each entry is covered by the next one. -/
def walks (n : ℕ) : Set (List (Finset (Fin n))) :=
  {l | 2 ≤ l.length ∧ l.IsChain (· ⋖ ·)}

theorem main :
    (∀ n : ℕ, 3 ≤ n →
      (a n : ℤ) + (-(n : ℤ) - 4) * a (n - 1) + 4 * (n : ℤ) * a (n - 2) +
        4 * (-(n : ℤ) + 2) * a (n - 3) = 0) ∧
    ∀ n : ℕ, (walks n).ncard = a n := by
  sorry

end OMA.S_oeis_a066534_c2
