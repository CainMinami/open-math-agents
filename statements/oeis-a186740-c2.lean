-- corrects: oeis-a186740
import Mathlib

/-!
# OEIS A186740: column and row generating functions

Source: https://oeis.org/A186740

Credit: @max-otc

Corrected edition of oeis-a186740. The name of the entry prints the array as
T(n,q) = 2^(2n) * sum_{j=1..n+1} cos(j*Pi/(2q+1))^(2n). The upper limit n+1 is a slip for q: the sum
runs over the q angles j*Pi/(2q+1), 1 <= j <= q. The array printed in the entry has the rows
  1, 2, 3, 4, ...;  1, 3, 5, 7, ...;  1, 7, 13, 19, ...;  1, 18, 38, 58, ...;  1, 47, 117, 187, ...
(n = 0, 1, 2, 3, 4 and q = 1, 2, 3, 4, ...), which are the values with upper limit q. With the
limit n+1 the row n = 0 would be constant 1,
and the column generating function
fails already for q = 1 (the coefficient for n = 1 would be 2, not 1). Here T(n,q) = 2^(2n) * sum_{j=1..q} cos(j*Pi/(2q+1))^(2n), with
n >= 0 and q >= 1; the two conjectures are unchanged. The entry cites S. Barbero, Dickson
Polynomials, Chebyshev Polynomials, and Some Conjectures of Jeffery, J. Integer Seq. 17 (2014),
14.3.8, for related results.

Claim (conjunction of two conjectures):
(1) For each q ≥ 1, the g.f. of column q (in x^n) equals
  (sum_{r=0..q-1} (q-r)(-1)^r C(2q-r,r) x^r) / (sum_{s=0..q} (-1)^s C(2q-s,s) x^s),
stated as: column series times the denominator equals the numerator, as formal power series over ℝ.
(2) For each n ≥ 0, the row series times (1-x)^2 is a polynomial.
The row series is taken as sum_{q≥1} T(n,q) x^(q-1) (the shift by x does not affect the polynomial claim).
-/

namespace OMA.S_oeis_a186740_c2

open PowerSeries

/-- The array entry T(n,q), as a real number, with the sum over the q angles. -/
noncomputable def T (n q : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n) *
    ∑ j ∈ Finset.Icc 1 q, Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1)) ^ (2 * n)

/-- Numerator series of the conjectured column g.f. -/
noncomputable def num (q : ℕ) : PowerSeries ℝ :=
  ∑ r ∈ Finset.range q,
    algebraMap ℝ (PowerSeries ℝ)
      (((q : ℝ) - r) * (-1) ^ r * ((Nat.choose (2 * q - r) r : ℕ) : ℝ)) * X ^ r

/-- Denominator series of the conjectured column g.f. -/
noncomputable def den (q : ℕ) : PowerSeries ℝ :=
  ∑ s ∈ Finset.range (q + 1),
    algebraMap ℝ (PowerSeries ℝ)
      ((-1) ^ s * ((Nat.choose (2 * q - s) s : ℕ) : ℝ)) * X ^ s

theorem main :
    (∀ q : ℕ, 1 ≤ q →
      PowerSeries.mk (fun n => T n q) * den q = num q) ∧
    (∀ n : ℕ, ∃ H : Polynomial ℝ,
      PowerSeries.mk (fun k => T n (k + 1)) * (1 - X) ^ 2 = (H : PowerSeries ℝ)) := by
  sorry

end OMA.S_oeis_a186740_c2
