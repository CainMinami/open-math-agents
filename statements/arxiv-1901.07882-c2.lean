-- corrects: arxiv-1901.07882
import Mathlib

/-!
Goldbach's like conjectures arising from arithmetic progressions whose first two terms are primes,
https://arxiv.org/abs/1901.07882
Romeo Meštrović

Question: let S_m(p, q) be the sum of the first m terms of the arithmetic progression p, q, 2q - p, ....
Conjecture 1.6: "For each even positive integer a greater than 2 there exist a positive integer n and odd
primes p and q such that a = S_{2n}(p, q)". Conjecture 1.8: the same for odd a > 2 with S_{2n+1}(p, q).

Partial answer, for the conjectures as printed (they do not ask for p ≠ q):
(1) every even a > 2 that is not a power of 2 is represented;
(2) so Conjecture 1.6 is equivalent to its restriction to the powers 2^k with k ≥ 2;
(3) Conjecture 1.6 holds for all even a with 2 < a < 2^26;
(4) every odd composite a is represented as in Conjecture 1.8;
(5) for a prime a = 2m + 1 with m ≥ 2, a is represented if and only if 2km + 1 and 2k(m - 1) + 1 are both
prime for some k ≥ 1;
(6) a = 3 is not represented, so Conjecture 1.8 has to start at a = 5.
In (1) and (4) the representation is a constant progression p = q, so these parts say nothing about the variant
with p ≠ q. Conjecture 1.6 for all powers of 2, and Conjecture 1.8 for all primes a ≥ 5, stay open.

The parent followed the abstract (all a > 1, an even number of terms, p < q), which fails by parity at a = 3.
We did not check whether these remarks are in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1901_07882_c2

/-- The sum of the first `m` terms of the arithmetic progression with first two terms `p`, `q`. -/
def S (m p q : ℕ) : ℤ := ∑ i ∈ Finset.range m, ((p : ℤ) + i * ((q : ℤ) - p))

/-- `a = S_{2n}(p, q)` for some `n ≥ 1` and odd primes `p`, `q`. -/
def RepEven (a : ℕ) : Prop :=
  ∃ n p q : ℕ, 0 < n ∧ p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ (a : ℤ) = S (2 * n) p q

/-- `a = S_{2n+1}(p, q)` for some `n ≥ 1` and odd primes `p`, `q`. -/
def RepOdd (a : ℕ) : Prop :=
  ∃ n p q : ℕ, 0 < n ∧ p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ (a : ℤ) = S (2 * n + 1) p q

theorem main :
    (∀ a : ℕ, Even a → 2 < a → (∀ k : ℕ, a ≠ 2 ^ k) → RepEven a) ∧
    ((∀ a : ℕ, Even a → 2 < a → RepEven a) ↔ ∀ k : ℕ, 2 ≤ k → RepEven (2 ^ k)) ∧
    (∀ a : ℕ, Even a → 2 < a → a < 2 ^ 26 → RepEven a) ∧
    (∀ a : ℕ, Odd a → 1 < a → ¬ a.Prime → RepOdd a) ∧
    (∀ m : ℕ, 2 ≤ m → (2 * m + 1).Prime →
      (RepOdd (2 * m + 1) ↔
        ∃ k : ℕ, 0 < k ∧ (2 * k * m + 1).Prime ∧ (2 * k * (m - 1) + 1).Prime)) ∧
    ¬ RepOdd 3 := by sorry

end OMA.S_arxiv_1901_07882_c2
