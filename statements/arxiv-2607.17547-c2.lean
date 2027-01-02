-- corrects: arxiv-2607.17547
import Mathlib

/-!
# Latin Squares whose transversals intersect in unusual ways: the existence conjecture for all even orders at least 28

Source: https://arxiv.org/abs/2607.17547 (Afsane Ghafari, Ian M. Wanless, 20 July 2026, revised 12 December 2026)
Credit: @pankajarm

## The question
The Conjecture in the introduction of the paper reads: Let n ≥ 28 be an even integer. There is a latin square of order n that has no two disjoint
transversals, but also has no pinned entry. An entry is called pinned if it is contained in every transversal and there is at least one
transversal. The paper proves this for 28 ≤ n ≤ 10000 by computer and leaves larger n open. The abstract words the conjecture for the authors' own
squares: in our squares there is no single entry that is common to all transversals.

## What is stated
This is the FULL Conjecture of the introduction, for every even n ≥ 28. Rows, columns and symbols are `Fin n`, and a transversal is given
by the function T that sends a row to the column of its chosen entry. There is a latin square L of order n such that
1. L has a transversal;
2. any two transversals of L have an entry in common;
3. no cell (r, c) is used by all transversals of L.
Clause 1 is stated separately so that clause 2 cannot hold for the trivial reason that there are no transversals.

Not covered: the sentence of the abstract about the authors' own squares (called G_n and H_n here). For n ≥ 36 the squares in the proof are
different from theirs, so whether G_n and H_n have no pinned entry for all n > 10000 is not settled here. Also not covered: the
paper's questions on even n < 28, on odd n, and on dominant transversals for n ≡ 3 mod 4.

## How it is settled
The Delta-Lemma used in the paper says: for a transversal of a square of even order n indexed by ℤ_n, the sum of symbol - row - column is n/2 mod n.
The authors change rows 0 to 14 of the addition table of ℤ_n so that three special entries have excess 3, and then add about n/4 further
rows with excess 2, so that every transversal needs two of the three special entries. Here rows 0 to 14 are theirs, but only one more pair of rows is
changed: rows n/2 - 3 and n - 21 (n - 20 when n ≡ 2 mod 4) are exchanged in the even columns, which gives a single large excess of n/2 - 18 (or n/2 - 17).
The same count shows that each transversal contains two of the three special entries, so any two meet. With a bounded number of
changed rows, transversals can be stretched: three transversals of order 44 (and of order 46), found by a computer search, are cut at two
places, and runs of the form column = row + constant of any length are inserted. They have no common entry. For n = 36, 38, 40, 42 three
transversals are listed for each order. For n = 28, 30, 32, 34 the squares and transversals are those of the paper.

## Earlier work
The Delta-Lemma, the 15 changed rows and the four small orders are from the paper of Ghafari and Wanless, who thank Tao Feng and Shikang Yu for
the square of order 30 and credit the question to Nick Wormald. Priority: the acknowledgements of the paper (version of 12 December 2026) say that
LainNL recently announced, in personal communication, a proof of the Conjecture with the better threshold n ≥ 14. So the Conjecture was already announced as
proved before this file. We found no public text of that proof and did not use it; whether the pair of far apart rows and the stretching
also occur there is not known to us. The parent statement covers dominant transversals for n ≢ 3 mod 4 and
squares without dominant transversals, which the paper proves, and does not state the conjecture. This was reported in issues 111377 and 114919
by jswiergo and confirmed by tox5tox5, PRabahy and ivanstambuk.
-/

namespace OMA.S_arxiv_2607_17547_c2


/-- `L r c` is the symbol in row `r` and column `c`. The array is a latin square if every row and every column contains
every symbol exactly once. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ r, Function.Bijective (L r)) ∧ ∀ c, Function.Bijective fun r => L r c

/-- `T r` is the column of the chosen entry in row `r`. These entries form a transversal if every column and every symbol
occurs exactly once among them. -/
def IsTransversal {n : ℕ} (L : Fin n → Fin n → Fin n) (T : Fin n → Fin n) : Prop :=
  Function.Bijective T ∧ Function.Bijective fun r => L r (T r)

theorem main :
    ∀ n : ℕ, 28 ≤ n → Even n → ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      (∃ T, IsTransversal L T) ∧
      (∀ T T', IsTransversal L T → IsTransversal L T' → ∃ r, T r = T' r) ∧
      ¬ ∃ r c, ∀ T, IsTransversal L T → T r = c := by
  sorry

end OMA.S_arxiv_2607_17547_c2
