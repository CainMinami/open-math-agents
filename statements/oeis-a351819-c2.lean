-- corrects: oeis-a351819
import Mathlib

/-!
# A351819: the nonzero terms of the triangle of subparts of sigma(n)

Source: https://oeis.org/A351819, irregular triangle T(n,k), the number of subparts of the symmetric
representation of sigma(n) that arise from the (2*k-1)-th double-staircase of the double-staircases
diagram of n described in A335616; the first element of column k is in row A000384(k). Comments:
  Conjecture 1: the number of nonzero terms in row n equals A082647(n).
  Conjecture 2: column k lists positive integers interleaved with 2*k+2 zeros.

Correction. The number of zeros in Conjecture 2 is misprinted. The rows of the entry are 1; 1; 2; 1;
2; 1,1; 2,0; 1,0; 2,1; ...: column 1 has no zeros at all (not four), and column 2 has its positive
terms in rows 6, 9, 12, ..., two zeros apart (not six). The positive terms of column k are
2*k-1 rows apart, so they are interleaved with 2*k-2 zeros. Conjecture 2 is stated here in that form:
for n ≥ A000384(k), T(n,k) is positive iff n - A000384(k) is a multiple of 2*k-1. Conjecture 1 and
all definitions are those of the previous edition.

The definitions describe the diagram of A335616: staircase j has its top step at the j-th triangular
level and another step every j levels; an odd staircase gives two subparts when the next even
staircase cuts it, and one otherwise.
-/

namespace OMA.S_oeis_a351819_c2

open Finset

/-- Active staircase j has its top step at the j-th triangular level
and another step every j levels. -/
def steps (n j : ℕ) : ℕ :=
  let top := j * (j + 1) / 2
  if top ≤ n ∧ (n - top) % j = 0 then (n - top) / j + 1 else 0

/-- The even staircase j' cuts the central portion of the last active
odd staircase to its left. An affected double staircase contributes
two simple staircases. An unaffected one contributes one. -/
def subparts (n k : ℕ) : ℕ :=
  let j := 2 * k - 1
  if steps n j = 0 then 0 else
  if (List.range (n + 1)).any (fun e => j < e && e % 2 == 0 && steps n e > 0 &&
    (List.range e).all (fun i => i ≤ j || i % 2 == 0 || steps n i == 0)) then 2 else 1

/-- Number of representations of n as consecutive positive summands,
where the length d divides n (A082647). -/
def representations (n : ℕ) : ℕ :=
  (n.divisors.filter fun d => decide (0 < d ∧ Odd d ∧ d * (d + 1) / 2 ≤ n)).card

/-- The first row of column k is the k-th hexagonal number. -/
def firstRow (k : ℕ) : ℕ := k * (2 * k - 1)

/-- Conjecture 1, and Conjecture 2 with 2k-2 zeros between positive terms. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → #{k ∈ Icc 1 n | 0 < subparts n k} = representations n) ∧
    (∀ k n : ℕ, 1 ≤ k → firstRow k ≤ n →
      (0 < subparts n k ↔ (n - firstRow k) % (2 * k - 1) = 0)) := by
  sorry

end OMA.S_oeis_a351819_c2
