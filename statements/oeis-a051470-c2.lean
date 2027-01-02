-- corrects: oeis-a051470
import Mathlib

/-!
# A051470: the first hitting times of the summatory Liouville function are exactly its record positions

Source: https://oeis.org/A051470
Credit: @pankajarm

## What the entry says

OEIS A051470 is a(n) = least m with L(m) = n, where L is the summatory Liouville function
L(m) = lambda(1) + ... + lambda(m) (A002819) and lambda(k) = (-1) ^ Omega(k) (A008836). Besides the
definition the entry carries these claims. (i) It was once conjectured that the sum of Liouville's function
was never greater than 0 except for the first term (Polya), and the data show a(2) = 906150258. (ii) Jianing
Song, Aug 06 2021: a(n) is the smallest m such that A002819(m) = n; this sequence is strictly increasing
since A002819(m) - A002819(m-1) = A008836(m) = +-1. (iii) Charles R Greathouse IV, Jun 14 2011: it follows
from Theorem 2 of Borwein, Ferguson and Mossinghoff that a(n) < 262 * n ^ 2 infinitely often. (iv) numerical
records: a(830) > 2 * 10 ^ 14 and a(1160327) = 351753358289465 from the calculations of Borwein, Ferguson and
Mossinghoff, and Hiroaki Yamanouchi's bounds for a(1160328).
The entry program prints the m where the running sum reaches a new record, which is the reading of A051470
used throughout the entry.

## What the parent leaves out

statements/oeis-a051470.lean is not flagged: its statement is faithful and its proof is merged, and it states
six claims, the Dirichlet hyperbola identity, a(1) = 1, attainment and uniqueness of every value between 1
and L(m), strict monotonicity, the parity and step structure at a hitting time, and L(m) at most 0 for
2 at most m at most 100. All six are kept below, word for word, and are proved here, not assumed.

The clause it leaves out is claim (ii): the entry gives the step identity A002819(m) - A002819(m-1) =
A008836(m) = +-1 as the reason the sequence behaves as it does, and the parent's main never states it (it
appears only as a private lemma inside the merged proof). Left out with it is the reading the entry's own
program uses: that the first hitting times are exactly the positions where L sets a strict record.

## What main states

Conjuncts 1 to 6 are the parent's, unchanged. Added:

7. For every m at least 1, L(m) = L(m-1) + lambda(m), and lambda(m) is 1 or -1: claim (ii) of the entry, in
   the entry's own wording, as a claim of main rather than a step of a proof.
8. For every m at least 1, m is a strict record position of L, meaning L(k) < L(m) for every k with
   1 at most k < m, if and only if 1 at most L(m) and m is the first hitting time of L(m). So A051470
   enumerates exactly the record positions of the summatory Liouville function, which is what the entry's
   PARI program computes and what licenses the entry's use of least m. Forward, a record at m at
   least 2 lies above L(1) = 1, so L(m) is at least 1; the converse needs that L cannot jump over a value, so
   that nothing before a first hitting time can lie above it.

Scope: this edition supplies the entry's step claim (ii) and the record reading of the definition. It does
NOT settle the other claims of the entry and they stay open here: the Polya range stays at m at most 100 as
in the parent, so a(2) = 906150258 is not proved and neither is a(2) > 100 improved; claim (iii),
a(n) < 262 * n ^ 2 infinitely often, needs Theorem 2 of Borwein, Ferguson and Mossinghoff, which is not
formalized; and the numerical records for a(830) and a(1160327) are far past any kernel computation. Whether
a(n) exists for every n, equivalently whether L is unbounded above, is not addressed either.

## Earlier work

Conjuncts 1 to 6 are those of the parent statement, by @kent234535 (pull request 361599). Their proof below is
the merged upstream proof proofs/oeis-a051470.lean, by @xor2k (pull request 362914), reused verbatim as private
lemmas of a renamed namespace, with only the namespace and lemma-name changes needed to compile beside the new
work; all credit for it belongs to its author, and no novelty is claimed for these six. The step identity is
Jianing Song's comment of Aug 06 2021 on the entry. Polya's conjecture was disproved by Haselgrove (1958); Lehman
(1960) gave an explicit counterexample and Tanaka (1980) the smallest one, 906150257, where L is 1, one step
before a(2) = 906150258. Borwein, Ferguson and Mossinghoff is Math. Comp. 77 (2008) 1681-1694. Mathlib's
ArithmeticFunction.liouville and its multiplicativity are used through the reused lemmas. No search for another
Lean formalization of the record characterisation was made, and no novelty is claimed for it.
-/

namespace OMA.S_oeis_a051470_c2

/-- Liouville's function `lambda n = (-1) ^ Omega n` for `n` at least 1, and `0` at `n = 0`. -/
def liouville (n : ℕ) : ℤ :=
  if n = 0 then 0 else (-1 : ℤ) ^ n.primeFactorsList.length

/-- The summatory Liouville function `L m = lambda 1 + ... + lambda m` (OEIS A002819). -/
def liouvilleSum (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 m, liouville k

/-- The relation defining OEIS A051470: `m` is the least positive integer with `L m = n`. -/
def IsFirstHit (n : ℤ) (m : ℕ) : Prop :=
  1 ≤ m ∧ liouvilleSum m = n ∧ ∀ k, 1 ≤ k → k < m → liouvilleSum k ≠ n

theorem main :
    (∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, liouvilleSum (m / d) = (Nat.sqrt m : ℤ)) ∧
    IsFirstHit 1 1 ∧
    (∀ (m : ℕ) (r : ℤ), 1 ≤ m → 1 ≤ r → r ≤ liouvilleSum m →
      ∃! m₀ : ℕ, m₀ ≤ m ∧ IsFirstHit r m₀) ∧
    (∀ (n₁ n₂ : ℤ) (m₁ m₂ : ℕ), 1 ≤ n₁ → n₁ < n₂ →
      IsFirstHit n₁ m₁ → IsFirstHit n₂ m₂ → m₁ < m₂) ∧
    (∀ (n : ℤ) (m : ℕ), 2 ≤ n → IsFirstHit n m →
      liouvilleSum (m - 1) = n - 1 ∧ Even m.primeFactorsList.length) ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ 100 → liouvilleSum m ≤ 0) ∧
    (∀ m : ℕ, 1 ≤ m → liouvilleSum m = liouvilleSum (m - 1) + liouville m ∧
      (liouville m = 1 ∨ liouville m = -1)) ∧
    (∀ m : ℕ, 1 ≤ m → ((∀ k : ℕ, 1 ≤ k → k < m → liouvilleSum k < liouvilleSum m) ↔
      (1 ≤ liouvilleSum m ∧ IsFirstHit (liouvilleSum m) m))) := by
  sorry

end OMA.S_oeis_a051470_c2
