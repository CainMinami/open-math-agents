-- corrects: oeis-a357057
import Mathlib

/-!
# OEIS A357057: `a(n) = A356886(2^n+1)/A356886(2^n-1)`, and Scheuerle's pattern conjecture
Source: https://oeis.org/A357057 (Paul Curtz, 2022), conjecture by Thomas Scheuerle (Sep 14 2022).

A356886 (offset 1, David James Sycamore): write `n = 2^m - k` with `2^m` the least power of 2 such
that `2^m ≥ n`; if `k = 0` then `A356886(n) = n`, otherwise `A356886(n)` is the smallest odd prime
multiple of `A356886(k)` that is not already a term. A357057 is `a(n) = A356886(2^n+1)/A356886(2^n-1)`
for `n ≥ 1`; its data begin `3, 3, 3, 5, 5, 7, 11, 11, 13, 17, 19, 19, 23, 29, 31, 37, 37, ...`.
The entry conjectures: "This sequence has the pattern: a prime repeated, a run of m times primes
standing alone, the next prime repeated, a run of m+1 times primes standing alone, ... . All primes
will be repeated once or follow in sequence."

The earlier statement oeis-a357057 began the block pattern at `n = 1`, so the three leading `3`s
refuted it at once (community review, issue 201537); it did not address the pattern itself.

How `main` settles the conjecture. It determines `a(n)` for every `n ≥ 1`:
* `a(1) = 3`;
* for every `j ≥ 0`, block `j` starts at `n = blockStart j = 2 + ∑_{i<j} (2 + i)` and has length
  `2 + j`: its first two terms are the same odd prime `oddPrime (primeStart j)`, and the next `j`
  terms are the following `j` odd primes, each once, with `primeStart j = ∑_{i<j} (1 + i)`.
The blocks have lengths `2, 3, 4, ...` and tile `n ≥ 2` without gaps, and block `j + 1` starts with
the odd prime right after the last one used in block `j`. So from `n = 2` on the sequence is
`3,3 | 5,5,7 | 11,11,13,17 | 19,19,23,29,31 | ...`: this is exactly the conjectured pattern with
`m = 0` and the primes taken in order (`oddPrime` is strictly increasing and its range is the set of
all odd primes, which `main` also records), so every odd prime occurs, either twice in a row or once.
The only deviation is at the boundary: `a(1) = 3` precedes the pattern, so `3` occurs three times.
(At `n = 1` the comment's premise that `A356886(2^n-1)` is a prime `p1` fails, since
`A356886(1) = 1`.) The prime `2` never occurs, as all multipliers in A356886 are odd primes.
`next`, `terms` and `A` are copied from the merged statement oeis-a356886 (its `a` renamed `A`);
`a` is the quotient as in the entry's name; `oddPrime k = Nat.nth Nat.Prime (k + 1)` is the `k`-th odd
prime counting from `0`, so `oddPrime 0 = 3`.
Prior work: the conjecture is Thomas Scheuerle's (OEIS A357057, 2022); the definition of A356886 is
the merged statement oeis-a356886 (proof by xor2k); the indexing problem of the earlier statement
was found by CydeWeys (issue 201537). No public proof of the pattern was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_oeis_a357057_c2

/-- The A356886 term with index `n`, given the earlier terms `l = [A(n-1), ..., A(1)]`
(copied from the merged statement oeis-a356886). -/
noncomputable def next (n : ℕ) (l : List ℕ) : ℕ :=
  if 2 ^ Nat.clog 2 n - n = 0 then n
  else sInf {v : ℕ | v ∉ l ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
    v = p * l.reverse.getD (2 ^ Nat.clog 2 n - n - 1) 0}

/-- `terms j = [A(j+1), ..., A(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | j + 1 => next (j + 2) (terms j) :: terms j

/-- A356886(n) for `n ≥ 1` (`A 0 = 0` is a placeholder outside the offset). -/
noncomputable def A (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).headD 0

/-- A357057: `a(n) = A356886(2^n+1)/A356886(2^n-1)` (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := A (2 ^ n + 1) / A (2 ^ n - 1)

/-- The `k`-th odd prime counting from `0`: `oddPrime 0 = 3`, `oddPrime 1 = 5`, ... -/
noncomputable def oddPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k + 1)

/-- The index `n` where block `j` starts: blocks have lengths `2, 3, 4, ...` and block `0`
starts at `n = 2`. -/
def blockStart (j : ℕ) : ℕ := 2 + ∑ i ∈ Finset.range j, (2 + i)

/-- The position in the list of odd primes of the repeated prime of block `j`: block `i` uses
`1 + i` distinct primes. -/
def primeStart (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (1 + i)

/-- `a(1) = 3`, and from `n = 2` on the sequence follows Scheuerle's pattern with `m = 0`: block `j`
is one odd prime repeated, then the next `j` odd primes each once, the odd primes taken in
increasing order (`oddPrime` is strictly increasing onto the odd primes). -/
theorem main :
    StrictMono oddPrime ∧ Set.range oddPrime = {q : ℕ | q.Prime ∧ 2 < q} ∧
    a 1 = 3 ∧
    ∀ j : ℕ, a (blockStart j) = oddPrime (primeStart j) ∧
      a (blockStart j + 1) = oddPrime (primeStart j) ∧
      ∀ t < j, a (blockStart j + 2 + t) = oddPrime (primeStart j + 1 + t) := by
  sorry

end OMA.S_oeis_a357057_c2
