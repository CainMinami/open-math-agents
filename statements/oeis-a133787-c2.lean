-- corrects: oeis-a133787
import Mathlib

/-!
# A133787 : a partition with a Latin tableau is wide (one direction of the wide partition conjecture)

Source: https://oeis.org/A133787
Credit: @pankajarm

## The entry
Name: 'Number of wide partitions whose first part is of size n.'
Comment: 'A wide partition is a partition with the property that any sub-partition (meaning, a partition obtained by taking some
of the parts) dominates its conjugate.'
Comment: 'A special case of Rota's Basis Conjecture is a generalization of the Dinitz Conjecture, namely that there is a
diagram - a Young Tableaux such that you see 1 through n in each row of size n and at most one of each digit in each column -
if and only if the partition is wide.'
Example: '... {2}, {2,1} and {2,2} are all wide partitions.'

## What is stated
This is a PARTIAL result: one of the two directions of the conjecture in the second comment, and the easy one.
1. If the diagram of a partition can be filled so that each row of length n contains each of n symbols once and no column
   contains a symbol twice, then the partition is wide.
2. The partitions {2}, {2,1} and {2,2} of the entry's example are wide, and {1,1} is not wide.
Conventions: a partition with r parts is a weakly decreasing function on the rows 0, ..., r-1 with positive values; columns and
symbols are numbered from 0, so a row of length n uses the symbols 0, ..., n-1. A sub-partition is given by a set S of rows.
It dominates its conjugate if for every k the sum of its k largest parts is at least the sum of the lengths of its first k
columns.
Not covered: the other direction, that every wide partition has such a filling, which is the open part; and the number of
wide partitions, that is, the values of the sequence.

## How it is settled
For a set S of rows, the cells in the first k columns are as many as the cells with a symbol below k, since a row of length n
has min(n, k) of each. A column of length c has at most min(c, k) cells with a symbol below k, and the sum of min(c, k) over
the columns is the sum of the k largest rows. This easy direction is known.

## Earlier work
The parent statement is an equivalence of two trivially true sentences and mentions neither partitions nor tableaux. Review
issue 136044 by jswiergo, confirmed by K0-3A, guiwi and tox5tox5. According to the reviewers the conjecture is due to Chow,
Fan, Goemans and Vondrák.
-/

namespace OMA.S_oeis_a133787_c2

/-- The row lengths of a partition with r parts: positive and weakly decreasing. -/
def IsPartition {r : ℕ} (len : Fin r → ℕ) : Prop := Antitone len ∧ ∀ i, 0 < len i

/-- The length of column j in the sub-partition formed by the rows in S. -/
def colLen {r : ℕ} (len : Fin r → ℕ) (S : Finset (Fin r)) (j : ℕ) : ℕ := (S.filter fun i => j < len i).card

/-- The first k rows among the rows in S (all of S if it has fewer than k rows). -/
def firstRows {r : ℕ} (S : Finset (Fin r)) (k : ℕ) : Finset (Fin r) :=
  S.filter fun i => (S.filter fun i' => i' < i).card < k

/-- The sub-partition formed by the rows in S dominates its conjugate. -/
def DominatesConjugate {r : ℕ} (len : Fin r → ℕ) (S : Finset (Fin r)) : Prop :=
  ∀ k : ℕ, ∑ j ∈ Finset.range k, colLen len S j ≤ ∑ i ∈ firstRows S k, len i

/-- A partition is wide if each of its sub-partitions dominates its conjugate. -/
def IsWide {r : ℕ} (len : Fin r → ℕ) : Prop := ∀ S : Finset (Fin r), DominatesConjugate len S

/-- T i j is the symbol in row i and column j, for j < len i. Each row of length n contains each symbol below n exactly once, and
no column contains a symbol twice. -/
def IsLatinTableau {r : ℕ} (len : Fin r → ℕ) (T : Fin r → ℕ → ℕ) : Prop :=
  (∀ i, ∀ s < len i, ∃! j, j < len i ∧ T i j = s) ∧
  (∀ i, ∀ j < len i, T i j < len i) ∧
  (∀ i i' j, j < len i → j < len i' → T i j = T i' j → i = i')

theorem main :
    (∀ (r : ℕ) (len : Fin r → ℕ), IsPartition len → (∃ T, IsLatinTableau len T) → IsWide len) ∧
    (IsWide ![2] ∧ IsWide ![2, 1] ∧ IsWide ![2, 2] ∧ ¬ IsWide ![1, 1]) := by
  sorry

end OMA.S_oeis_a133787_c2
