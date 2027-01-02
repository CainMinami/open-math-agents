-- corrects: oeis-a088164
import Mathlib

/-!
# A088164: Meštrović's power-sum characterization of Wolstenholme primes, over all n ≥ 2

Source: https://oeis.org/A088164 (comment of May 20 2015, citing R. Meštrović, 2012, Conjecture
2.10), which is R. Meštrović, *A congruence modulo n³ involving two consecutive sums of powers and
its applications*, arXiv:1211.4570 (J. Integer Seq. 17 (2014), Article 14.8.4):

> Conjecture 2.10. A positive integer n ≥ 2 is a Wolstenholme prime if and only if
> S_{n−2}(n) ≡ 0 (mod n³).

Here S_k(n) = 1^k + 2^k + ... + (n−1)^k, and a Wolstenholme prime (the terms of A088164) is a prime
p with binomial(2p−1, p−1) ≡ 1 (mod p⁴).

What was corrected (issue #371869, after #158073): the original edition quantified only over primes
p. For primes the equivalence is proved in the same paper just before the conjecture, so the
hypothesis `Nat.Prime p` removed exactly the open part of the conjecture, which is that no composite
n satisfies S_{n−2}(n) ≡ 0 (mod n³). This edition states the conjecture as the source does: for
every integer n ≥ 2, "n is a Wolstenholme prime" (n prime and binomial(2n−1, n−1) ≡ 1 mod n⁴) holds
if and only if S_{n−2}(n) ≡ 0 (mod n³). The sum, the binomial congruence and the moduli are those
of the original edition.
-/

namespace OMA.S_oeis_a088164_c2

/-- Meštrović's Conjecture 2.10: an integer n ≥ 2 is a Wolstenholme prime if and only if
`n³` divides `S_{n−2}(n) = ∑_{j=1}^{n−1} j^(n−2)`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ((Nat.Prime n ∧ Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD n ^ 4]) ↔
        (∑ j ∈ Finset.Ico 1 n, j ^ (n - 2)) ≡ 0 [MOD n ^ 3]) := by
  sorry

end OMA.S_oeis_a088164_c2
