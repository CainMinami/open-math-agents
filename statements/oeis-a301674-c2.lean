-- corrects: oeis-a301674
import Mathlib

/-!
# A301674: Mathar's formula for a coordination sequence of the "krs" net

Source: https://oeis.org/A301674, formula section, R. J. Mathar, Apr 01 2018:
  Equivalent conjecture: 9*a(n) = 40*n -18*(-1)^n -6*(-1)^n*A076118(n+1) +6*A049347(n)
  -4*A049347(n-1).

Correction. The entry prints no range. The previous edition asserted the identity for every
n >= 1, and it fails at n = 1: there 9*a(1) = 36, while the right side is 54. The g.f. of the
entry has numerator degree 8 and denominator degree 7, so the first two terms do not follow
the pattern of the later ones. This edition states the identity for every n >= 2. The
formula itself and all definitions are unchanged.

a(n) is given by the linear recurrence of the entry, which it marks as confirmed: the signature
is {-1,0,2,2,0,-1,-1} with the first nine terms 1, 4, 8, 14, 16, 26, 22, 34, 36.
A049347 has period 3: 1, -1, 0. A076118(n) = Sum_{k=n/2..n} k*(-1)^(n-k)*C(k,n-k); the terms
with k < n/2 vanish, so the sum below runs over 0 <= k <= n. Everything is stated in ℤ.
-/

namespace OMA.S_oeis_a301674_c2

/-- A301674(n), by the confirmed linear recurrence. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 4
  | 2 => 8
  | 3 => 14
  | 4 => 16
  | 5 => 26
  | 6 => 22
  | 7 => 34
  | 8 => 36
  | n + 9 => -a (n + 8) + 2 * a (n + 6) + 2 * a (n + 5) - a (n + 3) - a (n + 2)

/-- A049347(n): period 3, repeat [1, -1, 0]. -/
def A049347 (n : ℕ) : ℤ := if n % 3 = 0 then 1 else if n % 3 = 1 then -1 else 0

/-- A076118(n) = Sum_{k=n/2..n} k * (-1)^(n-k) * C(k, n-k). -/
def A076118 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℤ) * (-1) ^ (n - k) * (Nat.choose k (n - k) : ℤ)

/-- Mathar's identity for every n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    9 * a n = 40 * (n : ℤ) - 18 * (-1) ^ n - 6 * (-1) ^ n * A076118 (n + 1) + 6 * A049347 n -
      4 * A049347 (n - 1) := by
  sorry

end OMA.S_oeis_a301674_c2
