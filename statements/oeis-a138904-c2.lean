-- corrects: oeis-a138904
import Mathlib

/-!
# A138904, edition with both conjectures: rotational symmetries of binary expansions

Source: https://oeis.org/A138904
Credit: @pankajarm

The entry (offset 0, data 1, 1, 1, 2, 1, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 4, ...) is named: Number
of rotational symmetries in the binary expansion of a number. Its comments (Max Sills and Gary
Doran, April 2008) have two conjectures:

  Conjecture: For binary expansions of length n, there are d(n) distinct values that will show
  up as symmetries, where d is the divisor function. The symmetry values will be precisely the
  divisors of n.

  Conjecture: For numbers whose binary expansion has length n which has proper divisors which
  are all coprime: There will be only one number of length n with n symmetries. That number is
  2^n - 1. For each proper divisor d (excluding 1), you can generate all numbers of length n
  that have n/d symmetries like so: (2^0 + 2^d + 2^2d ... 2^(n-d)) * a, where
  2^(d-1) <= a < (2^d) - 1. The rest of the expansions of length n will have only the trivial
  symmetry.

What the earlier edition did: it stated the first conjecture only, and its docstring says that
the second conjecture is not stated. This edition states both, as a conjunction, with the
definition of the earlier edition.

Earlier work. The first conjunct is the statement of the earlier edition, proved in Lean by
@caa1982 (upstream pull request 22641 of 2026-11-28, shortened by @coulterj in pull request
154246); the review issue 337867 (@Cameron-Lyons) points to an earlier public Lean proof of the
same first conjecture in the repository 1khvled/oeis-conjectures-lean (file
OeisConjectures/A138904.lean, pushed 2026-11-27). None of these states the second conjecture;
only the second conjunct is new here.

Reading of the second conjecture.
* The hypothesis is that the proper divisors of n (the divisors less than n) are pairwise
  coprime. This holds exactly for n = 1, primes, squares of primes and products of two distinct
  primes. (Without it the description fails: for n = 8 and d = 4 the number 170 = 17 * 10 has 4
  symmetries, not 2.)
* The three sentences become three claims about the numbers m whose binary expansion has length
  n: (1) m has n symmetries exactly when m = 2^n - 1; (2) for a divisor d of n with 1 < d < n,
  m has n/d symmetries exactly when m = (2^0 + 2^d + ... + 2^(n-d)) * b for some b with
  2^(d-1) <= b < 2^d - 1; (3) every m that is neither 2^n - 1 nor of the form in (2) for any
  such d has exactly one symmetry.
* The letter a of the entry's formula is called b here, since a is the sequence.

Conventions. As in the earlier edition, `a m` counts the r with 0 ≤ r < L such that rotating the
list `Nat.digits 2 m` (length L, least significant digit first) by r places gives the same
list; r = 0 always counts for m ≥ 1.
-/

namespace OMA.S_oeis_a138904_c2

/-- A138904(m): the number of cyclic shifts fixing the binary expansion of `m`. -/
def a (m : ℕ) : ℕ :=
  ((Finset.range (Nat.digits 2 m).length).filter
    (fun r => (Nat.digits 2 m).rotate r = Nat.digits 2 m)).card

/-- The repunit-like factor `2^0 + 2^d + 2^(2d) + ... + 2^(n-d)` (for `d ∣ n`). -/
def rep (n d : ℕ) : ℕ := ∑ i ∈ Finset.range (n / d), 2 ^ (d * i)

/-- Both conjectures of the entry. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      {s : ℕ | ∃ m : ℕ, (Nat.digits 2 m).length = n ∧ a m = s} = {d : ℕ | d ∣ n}) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ d e : ℕ, d ∣ n → e ∣ n → d < n → e < n → d ≠ e → Nat.Coprime d e) →
      (∀ m : ℕ, (Nat.digits 2 m).length = n → (a m = n ↔ m = 2 ^ n - 1)) ∧
      (∀ d : ℕ, d ∣ n → 1 < d → d < n → ∀ m : ℕ, (Nat.digits 2 m).length = n →
        (a m = n / d ↔ ∃ b : ℕ, 2 ^ (d - 1) ≤ b ∧ b < 2 ^ d - 1 ∧ m = rep n d * b)) ∧
      (∀ m : ℕ, (Nat.digits 2 m).length = n → m ≠ 2 ^ n - 1 →
        (¬ ∃ d b : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧ 2 ^ (d - 1) ≤ b ∧ b < 2 ^ d - 1 ∧
          m = rep n d * b) → a m = 1)) := by
  sorry

end OMA.S_oeis_a138904_c2
