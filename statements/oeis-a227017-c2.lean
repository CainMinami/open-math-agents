-- corrects: oeis-a227017
import Mathlib

/-!
# A227017: floors of harmonic means over blockEnd blocks

Source: https://oeis.org/A227017 (offset 1). a(n) = floor(M(g(n-1)+1,..,g(n))), where M is the
harmonic mean and g(n) = n(3n-1)/2. The formula section has three lines marked "conjectured":
  a(n) = (1/4)*(1 - (-1)^n + 4*n + 6*n^2).
  a(n) = 2*a(n-1) - 2*a(n-3) + a(n-4) for n > 1.
  G.f.: (-1 - x - 2*x^2 - 3*x^3 + x^4)/((-1 + x)^3 (1 + x)).

Correction. The listed terms are 1, 3, 8, 17, 28, 43, ...
* The printed closed form gives 3, 8, 17, 28, ... at n = 1, 2, 3, 4, which is a(n+1). It is
  stated here with a(n+1) on the left, for every n >= 1. (At n = 0 it would give 0, not a(1) = 1.)
* The recurrence refers to a(n-4), so n >= 5 is needed, and at n = 5 it gives 27 instead of 28.
  The printed g.f. implies it exactly for n >= 6, the range used here.
* The g.f. is unchanged. Its constant term is 1 = a(1), so the coefficient of x^k is a(k+1).
  Both signs are changed and the denominator (1-x)^3*(1+x) = 1 - 2x + 2x^3 - x^4 is cleared.
-/

namespace OMA.S_oeis_a227017_c2

/-- g(n) = n(3n-1)/2. -/
def blockEnd (n : ℕ) : ℕ := n * (3 * n - 1) / 2

/-- The floor of the harmonic mean of the integers g(n-1)+1, ..., g(n), for n ≥ 1. -/
def a (n : ℕ) : ℤ :=
  let before := blockEnd (n - 1)
  let count := blockEnd n - before
  let reciprocals := (List.range count).map fun i =>
    (1 : ℚ) / ((before + i + 1 : ℕ) : ℚ)
  ⌊(count : ℚ) / reciprocals.sum⌋

open PowerSeries in
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      4 * a (n + 1) = 1 - (-1 : ℤ) ^ n + 4 * (n : ℤ) + 6 * (n : ℤ) ^ 2) ∧
    (∀ n : ℕ, 6 ≤ n →
      a n = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)) ∧
    PowerSeries.mk (fun k => a (k + 1)) * ((1 - X) ^ 3 * (1 + X)) =
      1 + X + 2 * X ^ 2 + 3 * X ^ 3 - X ^ 4 := by
  sorry

end OMA.S_oeis_a227017_c2
