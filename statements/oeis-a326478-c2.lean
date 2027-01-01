-- corrects: oeis-a326478
import Mathlib

/-!
# A326478 and A121707: Bernoulli denominators, odd fixed points, and anti-Carmichael numbers

Sources: https://oeis.org/A326478 (Peter Luschny, Jul 16 2019) and https://oeis.org/A121707
(Thomas Ordowski, Robert Israel, Andrzej Schinzel, 2015-2019).

Parent issue: `statements/oeis-a326478.lean` (PR #41982, flagged 2026-12-15;
`Credit: @luciusacarr`) formalizes only the empirical even-index formula
`a(2n) = [x^n] x*(2/(x-1)^2 - 1)` for `n ≥ 1`, which is immediate from `B(2n - 1) = 0` for
`n ≥ 2`. The open review flag notes that the substantive conjecture in A326478 is the
characterization of the odd fixed points `> 1` as A121707 (numbers `n > 1` with
`n^3 ∣ ∑_{k=1}^{n-1} k^n`), together with Ordowski's equivalences in A121707.

What is stated here (in `theorem main`):
1. Parent statement verbatim:
   `∀ n ≥ 1, a (2 * n) = coeff n ((X : PowerSeries ℚ) * (2 * ((X - 1) ^ 2)⁻¹ - 1))`.
2. Full characterization of the odd fixed points `> 1` of A326478 and A121707 for all `n : ℕ`
   with `1 < n` (pairwise equivalent):
   - (i) `Odd n ∧ a n = (n : ℚ)` (odd fixed point `> 1` of A326478);
   - (ii) `Odd n ∧ (n * bernoulli (n - 1)).den = (bernoulli (n - 1)).den`;
   - (iii) `Odd n ∧ Nat.Coprime n (bernoulli (n - 1)).den`;
   - (iv) `Odd n ∧ n ∣ ∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)` (Ordowski-Israel-Schinzel);
   - (v) `n ^ 3 ∣ ∑ k ∈ Finset.Ico 1 n, k ^ n` (definition of OEIS A121707);
   - (vi) `∀ p : ℕ, p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 1)` (anti-Carmichael numbers).
3. Elementary corollary noted in A121707: every term of A121707 is composite with smallest
   prime factor `≥ 5` (in particular, `a p = 1` for every prime `p`, as noted in A326478).

Conventions: `bernoulli k` is Mathlib's `B(k)` with `B(1) = -1/2` (matching OEIS/PARI `bernfrac`).
`Rat.den` is the positive reduced denominator.
Not covered: asymptotic density estimates for A121707, the non-semiprime sublist A321487, or
Ordowski's other comments about A267999/A306097/A317358.

Credit: @luciusacarr, @yhay81
-/

namespace OMA.S_oeis_a326478_c2

open PowerSeries

/-- `a(n) = n * denominator(n * B(n-1)) / denominator(B(n-1))`, with `B(1) = -1/2`. -/
def a (n : ℕ) : ℚ :=
  (n : ℚ) * ((n : ℚ) * bernoulli (n - 1)).den / (bernoulli (n - 1)).den

/-- Predicate defining OEIS A121707: `n > 1` and `n^3 ∣ ∑_{k=1}^{n-1} k^n`. -/
def IsA121707 (n : ℕ) : Prop :=
  1 < n ∧ n ^ 3 ∣ ∑ k ∈ Finset.Ico 1 n, k ^ n

/-- Anti-Carmichael condition: `n > 1` and `(p - 1) ∤ (n - 1)` for every prime `p ∣ n`. -/
def IsAntiCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 1)

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      a (2 * n) = coeff n ((X : PowerSeries ℚ) * (2 * ((X - 1) ^ 2)⁻¹ - 1))) ∧
    (∀ n : ℕ, 1 < n →
      ((Odd n ∧ a n = (n : ℚ)) ↔
       (Odd n ∧ ((n : ℚ) * bernoulli (n - 1)).den = (bernoulli (n - 1)).den))) ∧
    (∀ n : ℕ, 1 < n →
      ((Odd n ∧ ((n : ℚ) * bernoulli (n - 1)).den = (bernoulli (n - 1)).den) ↔
       (Odd n ∧ Nat.Coprime n (bernoulli (n - 1)).den))) ∧
    (∀ n : ℕ, 1 < n →
      ((Odd n ∧ Nat.Coprime n (bernoulli (n - 1)).den) ↔
       (Odd n ∧ n ∣ ∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)))) ∧
    (∀ n : ℕ, 1 < n →
      ((Odd n ∧ n ∣ ∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ↔
       IsA121707 n)) ∧
    (∀ n : ℕ, 1 < n →
      (IsA121707 n ↔ IsAntiCarmichael n)) ∧
    (∀ p : ℕ, p.Prime → a p = 1) ∧
    (∀ n : ℕ, IsA121707 n → ¬ n.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ n → 5 ≤ p) := by
  sorry

end OMA.S_oeis_a326478_c2
