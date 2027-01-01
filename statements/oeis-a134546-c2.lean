-- corrects: oeis-a134546
import Mathlib

/-!
# A134546, corrected edition: Selcoe's prime interval for the first column, and Hoying's theorem

Source: https://oeis.org/A134546
Credit: @pankajarm

The entry (offset 1) is named: Triangle read by rows: T(n, k) = Sum_{j=0..n} floor(j / k). Its
rows are 1; 3, 1; 6, 2, 1; 10, 4, 2, 1; ... and it carries two claims used here:
* Conjecture: For T(n, k) n >= k^(3/2), there is at least one prime in the interval
  [T(n-1, k+1), T(n, k)]. - Bob Selcoe, Aug 21 2016
* Theorem: For n >= 3*k, T(n, k) is composite. - Daniel Hoying, Jul 08 2020

The site problem text asks: Prove or disprove: for all integers 1 <= k <= n with n >= k^(3/2),
the interval [T(n-1,k+1), T(n,k)] contains at least one prime, where T(n,k) = Sum_{j=0..n}
floor(j/k).

What the parent edition (statements/oeis-a134546.lean, @stoyanov-x) states is that claim with no
further restriction, and the merged submission on the parent refutes it at (n, k) = (1, 1),
where T(0, 2) = 0 and T(1, 1) = 1 and the interval [0, 1] holds no prime.

Why the parent is flagged (upstream issue 116511, reporter chalu72, 2026-11-29, still open; site
review of 2026-11-30): (1, 1) is the degenerate first instance. The triangle has entries T(n, k)
only for 1 <= k <= n, so both ends of the interval are entries of the triangle only when
k + 2 <= n; T(0, 2) is the formula evaluated outside the triangle. chalu72 reports that the
conjecture holds in all 6195 instances with k + 2 <= n that he checked (1 <= k <= 39,
k + 2 <= n <= 259), the smallest being (n, k) = (3, 1) with interval [1, 6], and writes that a
faithful target adds k + 2 <= n.

With the faithful hypothesis k + 2 <= n the conjecture is open. This edition keeps the parent
definition of T word for word and states the part that can be settled:
1. the conjecture for the whole first column, k = 1: for every n >= 3 (that is, every n with
   k + 2 <= n when k = 1, and n >= 1^(3/2) is then automatic) the interval
   [T(n-1, 2), T(n, 1)] contains a prime;
2. Hoying's theorem: for k >= 1 and n >= 3*k, T(n, k) is a product of two factors greater
   than 1, so the right end of the interval is composite in all but finitely many instances of
   each column (for k >= 9 in every instance of the printed range, since k^(3/2) >= 3*k there).

Scope: main settles Selcoe's conjecture for the column k = 1 at every index where both ends are
entries of the triangle, and proves the entry's compositeness theorem. It does NOT prove the
conjecture for any k >= 2, which stays open; it does NOT claim that the printed statement is
true as printed (its only counterexample, (n, k) = (1, 1), is outside the triangle and is
already refuted on the parent); and it does NOT give the count of primes in an interval.

Earlier work: the triangle, Selcoe's conjecture (Aug 21 2016) and Hoying's theorem
(Jul 08 2020) are the OEIS entry A134546. The correction k + 2 <= n, the observation that
T(0, 2) lies outside the triangle, and the numerical check of 6195 instances are chalu72 in
upstream issue 116511 (2026-11-29),
https://github.com/lefttosolve2/open-math-agents/issues/116511 . Part 1 is Bertrand's
postulate (Chebyshev 1852) applied to the lower end, in Mathlib as
Nat.exists_prime_lt_and_le_two_mul. Part 2 is Hoying's published theorem, so only the Lean
formalization is claimed for it. The parent statement is @stoyanov-x. No earlier public Lean
proof of either part was found by: upstream search/issues and search/pull-request on a134546
and on oeis-a134546-c2, search/commits, search/code for A134546 language:Lean (2 hits, both
unrelated generated data files, in AxiomMath/CFSG and scottnarmstrong/KAM-dev), repository
searches in thatnealpatel/proofs, the-omega-institute/trureturing,
google-deepmind/formal-papers, TauCetiProject/TauCeti, GurdjieffTrader/lean-aportes,
primaryhosting/brockian-mathematics, NOELOO6/lean-conjecture-proofs, mhogrefe/azurite,
cslib-community/cslib-frontier (0 hits each), and the live OEIS entry, whose %H lines give only
De Vlieger's b-file.
-/

namespace OMA.S_oeis_a134546_c2

/-- The row-`n`, column-`k` entry of the triangle. -/
def T (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), j / k

/-- Selcoe's conjecture for the column `k = 1`, and Hoying's compositeness theorem. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → ∃ p : ℕ, p.Prime ∧ T (n - 1) 2 ≤ p ∧ p ≤ T n 1) ∧
    (∀ n k : ℕ, 1 ≤ k → 3 * k ≤ n → ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ T n k = u * v) := by
  sorry

end OMA.S_oeis_a134546_c2
