-- corrects: oeis-a245322
import Mathlib

/-!
# A245322: e.g.f. Sum sin(n*x)^n, Bala's parity and periodicity, and the exact period for p <= 19

Source: https://oeis.org/A245322
Credit: corrected version by @pankajarm (former edition on main; its statement and proof are kept for conjuncts (1) to (3)).

**The entry.** A245322 (offset 0, Vaclav Kotesovec, Nov 05 2014): Expansion of e.g.f.
Sum_{n>=0} sin(n*x)^n. Comment: It appears that for n >= 1, a(2*n) is even and a(2*n-1) is odd.
Conjecture: Let p be prime. The sequence obtained by reducing a(n) modulo p for n >= 1 is purely
periodic. If p = 4*m + 1 the period appears to be p - 1, while if p = 4*m + 3 the period appears
to be 2*(p - 1). Cf. A224899 and A221078. - Peter Bala, May 31 2022

**The slip.** The former edition proved only that p - 1 (resp. 2*(p - 1)) is a period, not that
it is the period (the least one).

**What is stated.** The former edition's model is kept: `partOdd n m` counts partitions of an
n-set into m blocks of odd size, and a(n) = Sum_{m=0..n} (-1)^((n-m)/2) * m^n * m! * partOdd(n, m)
(the coefficient formula of the e.g.f.). `main` proves (1) the parity claim, (2) and (3) that p - 1
(p = 1 mod 4) and 2*(p - 1) (p = 3 mod 4) are periods of a(n) mod p for n >= 1 (the former
edition's conjuncts), and (4) for every prime 3 <= p <= 19 no smaller q > 0 is a period: for each
such q some n >= 1 has a(n + q) not congruent to a(n) mod p. So for these p the least period is
exactly the one Bala gives (4, 4, 12, 20, 12, 16, 36 for p = 3, 5, 7, 11, 13, 17, 19).

This is a partial answer: it settles the periodicity for all odd primes (and, by (1), period 2
for p = 2) and the exact period for p <= 19; the exact period for primes p > 19 is not covered.

**Earlier work.** The former edition (on main) proves (1) to (3); its proof is reused here with
credit (the sOdd engine and the periodicity step). The site review of the former edition computed
the minimal periods 4, 4, 12, 20, 12 for p = 3, 5, 7, 11, 13. No Lean proof of (4) was found (the
entry's links, the site's review files, our lists of other pairs).
-/

namespace OMA.S_oeis_a245322_c2

/-- Number of partitions of an `n`-element set into `m` blocks of odd size. -/
def partOdd : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | n + 1, m + 1 => ∑ j ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * j) * partOdd (n - 2 * j) m
termination_by n _ => n
decreasing_by omega

/-- Sequence A245322: `a(n) = Sum_{m = 0..n} (-1)^((n - m) / 2) * m^n * m! * partOdd(n, m)`. -/
def a (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ ((n - m) / 2) * ((m ^ n * m.factorial * partOdd n m : ℕ) : ℤ)

theorem main :
    (∀ n : ℕ, 1 ≤ n → Even (a (2 * n)) ∧ Odd (a (2 * n - 1))) ∧
    (∀ p n : ℕ, p.Prime → p % 4 = 1 → 1 ≤ n → a (n + (p - 1)) ≡ a n [ZMOD p]) ∧
    (∀ p n : ℕ, p.Prime → p % 4 = 3 → 1 ≤ n → a (n + 2 * (p - 1)) ≡ a n [ZMOD p]) ∧
    (∀ p q : ℕ, p.Prime → 3 ≤ p → p ≤ 19 → 0 < q →
      q < (if p % 4 = 1 then p - 1 else 2 * (p - 1)) →
      ∃ n : ℕ, 1 ≤ n ∧ ¬ a (n + q) ≡ a n [ZMOD p]) := by
  sorry

end OMA.S_oeis_a245322_c2
