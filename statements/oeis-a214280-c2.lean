-- corrects: oeis-a214280
import Mathlib

/-!
# Binary descendants of primes and Cunningham chains (OEIS A214280)

Source: OEIS A214280, name: "Total number of primes which can be reached via Cunningham chains,
starting with prime(n), not counting this starting prime." Comments: "Prime q is a binary descendant
of prime p if 2*p-1 <= q <= 2*p+1." and "It is conjectured there are arbitrarily big terms (see the
MathWorld link)."

**What was wrong.** In the earlier file the inductive definition of a descendant had only a step
from an earlier descendant, and no first step from p itself. So no prime had a descendant, and the
statement was false for this reason alone. The accepted disproof uses only this.

**What changed.** The first step is added: a direct descendant of p is a descendant of p.
Descendants are the transitive closure of the direct step.

Notes.
* A prime q with 2p - 1 <= q <= 2p + 1 is 2p - 1 or 2p + 1, since 2p is not prime for a prime p. To
  avoid subtraction, the first case is written q + 1 = 2p.
* The set of descendants of p can be infinite as far as the definition goes, so "the term is bigger
  than M" is stated with a finite set of more than M descendants.
* The starting prime is never counted, since every descendant is larger than p.
* With these definitions a computer gives 7, 6, 3, 1, 2, 0, 0, 2, 1, 1, ..., and all 86 terms of the
  entry.
* For a prime p > 3 all descendants of p lie in one chain, of the first or of the second kind, so
  the conjecture says that there are arbitrarily long Cunningham chains. It follows from Dickson's
  conjecture and is open.
-/

namespace OMA.S_oeis_a214280_c2

/-- `q` is a prime with `q = 2p - 1` or `q = 2p + 1`. -/
def Step (p q : ℕ) : Prop := q.Prime ∧ (q + 1 = 2 * p ∨ q = 2 * p + 1)

/-- `q` is reached from `p` by one or more steps. -/
def Descendant (p q : ℕ) : Prop := Relation.TransGen Step p q

/-- **Conjecture (A214280).** There are primes with arbitrarily many descendants. -/
theorem main : ∀ M : ℕ, ∃ p : ℕ, p.Prime ∧ ∃ s : Finset ℕ,
    M < s.card ∧ ∀ q ∈ s, Descendant p q := by
  sorry

end OMA.S_oeis_a214280_c2
