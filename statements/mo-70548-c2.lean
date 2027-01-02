-- corrects: mo-70548
import Mathlib

/-!
# Divisibility structure and exact Fermat-prime thresholds for `gcd(2^(2^n) - 1, 3^(2^n) - 1)`

MathOverflow 70548 studies the factors of `a n = gcd(2^(2^n) - 1, 3^(2^n) - 1)`, noting
that `2^(2^n) - 1` is the product of Fermat numbers `F_k = 2^(2^k) + 1` (`k < n`),
`3^(2^n) - 1 = 2 * ∏_{k < n} (3^(2^k) + 1)`, Fermat primes divide `a_n`, and for
`20 ≤ n ≤ 36`, `a_n` is divisible by `5 * 17 * 257 * 65537 * 13631489`.

The previous edition only checked `20 ≤ n ≤ 24`. This corrected statement proves general
theorems for ALL `n, k : ℕ`:
1. **Fermat & generalized-Fermat product factorizations and pairwise coprimality:**
   - `∀ n, 2 ^ (2 ^ n) - 1 = ∏ k ∈ Finset.range n, fermat k`
   - `∀ n, 3 ^ (2 ^ n) - 1 = 2 * ∏ k ∈ Finset.range n, (3 ^ (2 ^ k) + 1)`
   - `∀ i j, i ≠ j → Nat.Coprime (fermat i) (fermat j)`
2. **Exact product decomposition, divisibility chain, and small prime obstructions:**
   - `∀ n, a n = ∏ k ∈ Finset.range n, Nat.gcd (fermat k) (3 ^ (2 ^ n) - 1)`
   - `∀ n, a n ∣ a (n + 1)`
   - `∀ n, ¬ (2 ∣ a n) ∧ ¬ (3 ∣ a n)`
3. **Every prime factor `p ∣ a n` is a Fermat factor satisfying Euler–Lucas `2^(k+1) ∣ p - 1`
   and a `3^(2^j) + 1` factor:**
   `∀ n p, p.Prime → p ∣ a n → (∃ k < n, p ∣ fermat k ∧ 2 ^ (k + 1) ∣ p - 1) ∧ (∃ j < n, p ∣ 3 ^ (2 ^ j) + 1)`.
4. **Exact Fermat-prime threshold theorem (Pépin / Quadratic Reciprocity):**
   For EVERY `k ≥ 1` such that `F_k = 2^(2^k) + 1` is prime, and EVERY `n : ℕ`:
   `fermat k ∣ a n ↔ 2 ^ k ≤ n`.
5. **Universal divisibility for ALL `n ≥ 20` and exact initial values `a 0 .. a 4`:**
   `∀ n, 20 ≤ n → 5 * 17 * 257 * 65537 * 13631489 ∣ a n`, and
   `a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 5 ∧ a 4 = 85`.

Source: https://mathoverflow.net/questions/70548
-/

namespace OMA.S_mo_70548_c2

/-- The `k`-th Fermat number `F_k = 2 ^ (2 ^ k) + 1`. -/
def fermat (k : ℕ) : ℕ := 2 ^ (2 ^ k) + 1

/-- The sequence `a n = gcd(2 ^ (2 ^ n) - 1, 3 ^ (2 ^ n) - 1)`. -/
def a (n : ℕ) : ℕ := Nat.gcd (2 ^ (2 ^ n) - 1) (3 ^ (2 ^ n) - 1)

theorem main :
    (∀ n : ℕ, 2 ^ (2 ^ n) - 1 = ∏ k ∈ Finset.range n, fermat k) ∧
    (∀ n : ℕ, 3 ^ (2 ^ n) - 1 = 2 * ∏ k ∈ Finset.range n, (3 ^ (2 ^ k) + 1)) ∧
    (∀ i j : ℕ, i ≠ j → Nat.Coprime (fermat i) (fermat j)) ∧
    (∀ n : ℕ, a n = ∏ k ∈ Finset.range n, Nat.gcd (fermat k) (3 ^ (2 ^ n) - 1)) ∧
    (∀ n : ℕ, a n ∣ a (n + 1)) ∧
    (∀ n : ℕ, ¬ (2 ∣ a n) ∧ ¬ (3 ∣ a n)) ∧
    (∀ n p : ℕ, p.Prime → p ∣ a n →
      (∃ k < n, p ∣ fermat k ∧ 2 ^ (k + 1) ∣ p - 1) ∧
      (∃ j < n, p ∣ 3 ^ (2 ^ j) + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → (fermat k).Prime → ∀ n : ℕ, fermat k ∣ a n ↔ 2 ^ k ≤ n) ∧
    (∀ n : ℕ, 20 ≤ n → 5 * 17 * 257 * 65537 * 13631489 ∣ a n) ∧
    (a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 5 ∧ a 4 = 85) := by
  sorry

end OMA.S_mo_70548_c2
