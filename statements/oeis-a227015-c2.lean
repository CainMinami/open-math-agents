-- corrects: oeis-a227015
import Mathlib

/-!
# A227015: floors of harmonic means of successive cubic intervals

Source: https://oeis.org/A227015 (offset 1). a(n) = floor(M(g(n-1)+1, ..., g(n))), where M is the
harmonic mean and g(n) = n^3 + n^2 + n + 1. The formula section has four conjectured lines:
  a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) + a(n-4) - 3*a(n-5) + 3*a(n-6) - a(n-7) for n > 2.
  G.f.: x*(2 + 2*x + 8*x^2 + 4*x^3 + 5*x^4 + 4*x^5 - 2*x^6 + 3*x^7 - 3*x^8 + x^9)
        /((x - 1)^4*(1 + x + x^2 + x^3)).
  a(n) = (1/2)*((-1)^(n - 1)! + 2*n^3 - n^2 + n + 3 + 2*floor(max(0, n - 4)/4)).
  E.g.f.: (1/24)*exp(-x)*(exp(x)*(6*sin(x) + 6*cos(x) + 4*x^3 - 24)
          + exp(2*x)*(24*x^3 + 60*x^2 + 30*x + 15) + 3).

Correction. The printed range of the recurrence contradicts the printed g.f., whose numerator has
degree 10. The recurrence uses a(n-7), so it needs n >= 8, and it fails at n = 8, 9 and 10: for
example a(8) = 487, while the right side is 484. The g.f. implies it exactly for n >= 11, the
range used here. The other three lines are unchanged, and so is the definition of a(n).

Conventions. The coefficient at index 0 is padding for the two generating functions. The g.f. is
stated after multiplying by its denominator, whose constant term is 1. In the third line the
exponent of -1 is (n-1)!, and natural subtraction gives max(0, n - 4).
-/

namespace OMA.S_oeis_a227015_c2

/-- g(n) = n^3 + n^2 + n + 1. -/
def g (n : ℕ) : ℕ := n ^ 3 + n ^ 2 + n + 1

/-- The floor of the harmonic mean of the integers g(n-1)+1, ..., g(n), for n ≥ 1. -/
def a (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    let first := g (n - 1) + 1
    let count := g n - g (n - 1)
    let reciprocals := (List.range count).map fun j => (1 : ℚ) / (first + j : ℕ)
    ⌊(count : ℚ) / reciprocals.sum⌋

open PowerSeries in
theorem main :
    (∀ n : ℕ, 11 ≤ n → a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) +
      a (n - 4) - 3 * a (n - 5) + 3 * a (n - 6) - a (n - 7)) ∧
    (PowerSeries.mk a * ((X - 1) ^ 4 * (1 + X + X ^ 2 + X ^ 3)) =
      X * (2 + 2 * X + 8 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4 + 4 * X ^ 5 - 2 * X ^ 6 +
        3 * X ^ 7 - 3 * X ^ 8 + X ^ 9)) ∧
    (∀ n : ℕ, 0 < n → 2 * a n = (-1 : ℤ) ^ ((n - 1).factorial) +
      2 * (n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) + 3 + 2 * (((n - 4) / 4 : ℕ) : ℤ)) ∧
    (∀ x : ℝ, HasSum (fun n : ℕ => (a n : ℝ) * x ^ n / n.factorial)
      (Real.exp (-x) / 24 *
        (Real.exp x * (6 * Real.sin x + 6 * Real.cos x + 4 * x ^ 3 - 24) +
         Real.exp (2 * x) * (24 * x ^ 3 + 60 * x ^ 2 + 30 * x + 15) + 3))) := by
  sorry

end OMA.S_oeis_a227015_c2
