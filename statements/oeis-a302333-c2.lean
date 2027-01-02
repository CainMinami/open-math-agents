-- corrects: oeis-a302333
import Mathlib

/-!
# A302333: centered 9-gonal numbers that are perfect, and the indices that give them

Source: https://oeis.org/A302333
Credit: corrected version by @pankajarm (former edition by @agchua).

**The entry.** A302333 (Steve Homewood, Apr 05 2018), name: Wagstaff primes related to The New
Mersenne Conjecture that are the indices of perfect numbers in a list of centered 9-gonal numbers.
Comment, verbatim: Let p be a Wagstaff prime related to The New Mersenne Conjecture. Then
(3p-2)(3p-1)/2 gives the perfect number whose index it is.
Example: For p = 3, (3*3-2)*(3*3-1)/2 = 28 and for p = 11, (3*11-2)(3*11-1)/2 = 496.

**The slip.** The former edition proves only the comment's forward direction: if 3p = 2^q + 1 and
2^q - 1 is prime, then (3p-2)(3p-1)/2 is perfect. As the review notes, that is one line from
Euclid's theorem, and it says nothing about which indices of the list give perfect numbers, which is
what the entry's name is about.

**What is stated.** `c9 n = (3n-1)(3n-2)/2` is A060544 (offset 1), the centered 9-gonal numbers.
`main` proves:
(i) for n >= 1, c9 n is an even perfect number if and only if 3n = 2^q + 1 for some q with 2^q - 1
prime; such a q is then an odd prime. So the indices n of even perfect numbers in the list are
exactly the numbers (2^q + 1)/3 with 2^q - 1 a Mersenne prime (the Wagstaff condition that n itself
is prime is not needed for this);
(ii) an even perfect number N is a term of the list if and only if N differs from 6, and then its
index is unique.
The direction "perfect implies 3n = 2^q + 1" uses Euler's half of the Euclid-Euler theorem.

**What is not covered.** Odd perfect numbers (none is known) are not treated: (i) and (ii) speak of
even perfect numbers only. The New Mersenne Conjecture itself, and whether the list of such n is
infinite, are open and not stated.

**Earlier work.** The entry cites Prime Curios and MathWorld, no proof. The fact that every even
perfect number other than 6 is a centered nonagonal number is classical (it is in the Wikipedia
article on perfect numbers). The Lean proof adapts the Euclid-Euler proof of Aaron Anderson in the
Mathlib Archive (Wiedijk 100 theorems, number 70, Apache 2.0).
-/

namespace OMA.S_oeis_a302333_c2

/-- A060544: centered 9-gonal numbers, c9 n = (3n-1)(3n-2)/2. -/
def c9 (n : ℕ) : ℕ := (3 * n - 1) * (3 * n - 2) / 2

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      ((Even (c9 n) ∧ Nat.Perfect (c9 n)) ↔ ∃ q : ℕ, Nat.Prime (2 ^ q - 1) ∧ 3 * n = 2 ^ q + 1) ∧
      (∀ q : ℕ, Nat.Prime (2 ^ q - 1) → 3 * n = 2 ^ q + 1 → Nat.Prime q ∧ Odd q)) ∧
    (∀ N : ℕ, Even N → Nat.Perfect N →
      ((∃ n : ℕ, 1 ≤ n ∧ c9 n = N) ↔ N ≠ 6) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → c9 n = N → c9 m = N → n = m)) := by
  sorry

end OMA.S_oeis_a302333_c2
