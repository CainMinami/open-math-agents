-- corrects: oeis-a279859
import Mathlib

/-!
# Two congruences modulo p³ with harmonic numbers and Bernoulli numbers

Source: OEIS A279859, comment by Zhi-Wei Sun (2016), Conjecture, part (ii): "For any prime p > 3, we
have the congruences p*Sum_{k=1..p-1} (3*H(k-1)^2 + 4*H(k-1)/k)/(k^2*binomial(2k,k)) ==
-3*H(p-1)/p^2 - p^2/5*B_{p-5} (mod p^3) and Sum_{k=1..p-1} (3*H(k)^2 - 4*H(k)/k)*binomial(2k,k)/k ==
6*H(p-1)/p^2 + (8/5)*p^2*B_{p-5} (mod p^3)."

**What was wrong.** The earlier statement left out the second congruence and the prime p = 5. It
also contained part (i) of the conjecture, the identity with π⁴/360, which has been proved since (W.
Chu, Mathematical Notes 109 (2021); see also arXiv:2203.04184).

**What changed.** `main` is now the whole of part (ii), both congruences, for every prime p > 3.
Part (i) is left out because it is no longer open.

Notes.
* `H` is Mathlib's `harmonic`, with H(0) = 0. `bernoulli` is Mathlib's, with B_0 = 1; the convention
  for B_1 does not matter, since p − 5 is never 1.
* The congruences are between rational numbers. `CongrMod p x y` says that x − y is p³ times a
  rational number whose denominator is not divisible by p.
* Checked by computer for every prime 5 ≤ p ≤ 43: both hold.
* The entry says that the first congruence gives a(n) ≡ −B_{p−5}/5 (mod p) for p = prime(n).
-/

namespace OMA.S_oeis_a279859_c2

/-- `x ≡ y (mod p³)` for rational numbers: `x - y = p³ q` with `p` not dividing the denominator
of `q`. -/
def CongrMod (p : ℕ) (x y : ℚ) : Prop :=
  ∃ q : ℚ, ¬ p ∣ q.den ∧ x - y = (p : ℚ) ^ 3 * q

/-- Part (ii) of the conjecture in OEIS A279859. -/
theorem main :
    ∀ p : ℕ, p.Prime → 3 < p →
      CongrMod p
        ((p : ℚ) * ∑ k ∈ Finset.Icc 1 (p - 1),
          (3 * harmonic (k - 1) ^ 2 + 4 * harmonic (k - 1) / k) /
            ((k : ℚ) ^ 2 * (Nat.choose (2 * k) k : ℚ)))
        (-3 * harmonic (p - 1) / (p : ℚ) ^ 2 - (p : ℚ) ^ 2 / 5 * bernoulli (p - 5)) ∧
      CongrMod p
        (∑ k ∈ Finset.Icc 1 (p - 1),
          (3 * harmonic k ^ 2 - 4 * harmonic k / k) * (Nat.choose (2 * k) k : ℚ) / k)
        (6 * harmonic (p - 1) / (p : ℚ) ^ 2 + 8 / 5 * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
  sorry

end OMA.S_oeis_a279859_c2
