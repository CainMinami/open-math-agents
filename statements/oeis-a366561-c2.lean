-- corrects: oeis-a366561
import Mathlib

/-!
# A366561: when does gcd(x^2 - y^2, n) take the value k?

Source: https://oeis.org/A366561, triangle T(n,k) = Sum_{y=1..n} Sum_{x=1..n}
[GCD(x^2 - y^2, n) = k], "Conjectures from Ridouane Oudra, Jun 17 2025", first line:
  T(n,k) = 0 iff k not divide n.

Correction. The direction "if k does not divide n then T(n,k) = 0" is right. The converse fails for
some even n, already in the example rows of the entry: row 4 is 8, 0, 0, 8, so T(4,2) = 0 although 2
divides 4. The reason is that x^2 - y^2 is never 2 mod 4. This is the only obstruction: for
1 ≤ k ≤ n, T(n,k) = 0 iff k does not divide n, or k = 2 (mod 4) and 4 divides n. In particular the
printed equivalence holds for every n that is not a multiple of 4. The definition of T(n,k) is
unchanged.
-/

namespace OMA.S_oeis_a366561_c2

/-- `T n k` counts the pairs `(x, y)` with `1 <= x, y <= n` and `gcd(x^2 - y^2, n) = k`. -/
def T (n k : ℕ) : ℕ :=
  ∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
    if Int.gcd ((x : ℤ) ^ 2 - (y : ℤ) ^ 2) (n : ℤ) = k then 1 else 0

/-- The zeros of the triangle; for n not divisible by 4 this is the printed line. -/
theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    (T n k = 0 ↔ ¬ k ∣ n ∨ (k % 4 = 2 ∧ 4 ∣ n)) := by
  sorry

end OMA.S_oeis_a366561_c2
