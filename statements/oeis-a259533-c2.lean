-- corrects: oeis-a259533
import Mathlib

/-!
# A259533: restricted barred preferential arrangements with 3 bars, counted

Source: https://oeis.org/A259533
Credit: @pankajarm

The entry. A259533 (offset 0), Number of restricted barred preferential arrangements of an n-set
having 3 bars in which 3 fixed sections are restricted sections and 1 section is a free section.
Data 1, 4, 18, 94, 582, 4294, ... (Sithembele Nkonkobe). Conjecture (Peter Bala): a(n) mod k is
eventually periodic with period dividing phi(k).

Earlier edition. The parent oeis-a259533 (its statement and proof are on the upstream default
branch) defines a(n) by the Stirling formula below (`stirling2`, `coeffG`, `a`, word for word) and
proves Bala's periodicity. The source clause it leaves out is the count itself: that a(n) counts the
arrangements named in the entry. The first conjunct supplies it; the second is the parent's
statement word for word; only the first is new.

What is stated. A barred preferential arrangement with 3 bars is a preferential arrangement (an
ordered partition of the n-set into j nonempty blocks, i.e. a surjection σ : Fin n → Fin j giving
each element the rank of its block) with 3 bars placed among the blocks, cutting the sequence into
4 sections. A restricted section holds at most one block; we take the three restricted sections
first and the free section last. The bars are then given by e : Fin 3 → Fin 2, the number of
blocks in each restricted section, with e₀ + e₁ + e₂ ≤ j; the remaining blocks form the free
section. `count n` sums the pairs (σ, e) over j ≤ n. (1) count n = a n for all n (count 0 = 1, the
empty arrangement). (2) The parent's periodicity statement.
-/

namespace OMA.S_oeis_a259533_c2

/-- Stirling numbers of the second kind `S(n, j)`. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | n + 1, j + 1 => (j + 1) * stirling2 n (j + 1) + stirling2 n j

/-- Coefficients of `(1 + u)^3 / (1 - u)`: `1, 4, 7, 8, 8, ...`. -/
def coeffG : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 7
  | _ + 3 => 8

/-- Sequence A259533: `a(n) = Sum_{j = 0..n} S(n, j) * j! * coeffG(j)`. -/
def a (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), stirling2 n j * j.factorial * coeffG j

/-- The number of restricted barred preferential arrangements of an n-set with 3 bars: an ordered
partition into `j` blocks (a surjection onto `Fin j`) and the block counts `e` of the three
restricted sections, the free section taking the other blocks. -/
def count (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1),
    (Finset.univ.filter fun p : (Fin n → Fin j) × (Fin 3 → Fin 2) =>
      Function.Surjective p.1 ∧ ∑ i, (p.2 i : ℕ) ≤ j).card

theorem main :
    (∀ n : ℕ, count n = a n) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a (n + Nat.totient k) ≡ a n [MOD k]) := by
  sorry

end OMA.S_oeis_a259533_c2
