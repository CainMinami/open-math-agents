-- corrects: oeis-a235804
import Mathlib

/-!
# A235804: the generating functions of the rows and columns of the array n - 2 + k*2^(n-3)

Source: https://oeis.org/A235804
Generating functions adapted from @ivillar. First-corona definitions adapted from
open-math-agents, statements/oeis-a233332.lean (Apache-2.0).
See https://oeis.org/A233332 and Jeffery's https://oeis.org/A233332/a233332_5.pdf.
The congruence conjecture is expressed as actual membership in the corresponding
row of A235804, with a nonnegative column index.

A235804 is the rectangular array A(n,k) = n - 2 + k*2^(n-3), with row index n ≥ 3 and column
index k ≥ 0, read by upward antidiagonals; data 1, 2, 2, 3, 4, 3, 4, 7, 6, 4, ...

Conjectures (in the comments of A235804):
* the g.f. for row n is F_n(x) = ((n-2) + (2^(n-3) - (n-2))*x)/(1-x)^2, n ≥ 3;
* the g.f. for column k is G_k(x) = (k+1 - 2*(k+1)*x + k*x^2)/((1-2*x)*(1-x)^2), k ≥ 0.

Formalization: generating functions are formal power series over ℤ, and each identity is stated
with the denominator cleared. Row n is the series Sum_{k ≥ 0} A(n,k) x^k. Column k starts at
row 3, so its series is Sum_{m ≥ 0} A(m+3,k) x^m (first terms k+1, 2k+2, 4k+3, as in G_k).
-/

namespace OMA.S_oeis_a235804_c2

/-- The four core parameters for index `m`, in the order used by Jeffery's
counting formula. -/
def coreParameter (n m : ℕ) (i : Fin 4) : ℕ :=
  1 + m / (n - 1) ^ (3 - i.val) % (n - 1)

/-- The angle available at side `i`, measured in units of `π / n`. -/
def availableAngle (n k m : ℕ) (i : Fin 4) : ℤ :=
  (if Even i.val then (k : ℤ) else (n : ℤ) - k) +
    (coreParameter n m (i - 1) : ℤ) - coreParameter n m i

/-- The number of compositions of the available angle into allowed parts.
A negative angle rules out the core. -/
def angleWays (n : ℕ) (angle : ℤ) : ℕ :=
  if angle < 0 then 0
  else (Finset.univ.filter fun c : Composition angle.toNat =>
    c.blocks.all fun part => decide (part ≤ n - 1)).card

/-- The number of first coronas of the rhombus with angles `k * π / n`
and `(n - k) * π / n`. -/
def coronaCount (n k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range ((n - 1) ^ 4),
    ∏ i : Fin 4, angleWays n (availableAngle n k m i)

open PowerSeries

/-- A(n,k) = n - 2 + k * 2^(n-3), for n ≥ 3 and k ≥ 0. -/
def A (n k : ℕ) : ℤ := (n : ℤ) - 2 + (k : ℤ) * 2 ^ (n - 3)

/-- First-corona row membership and both generating functions. -/
theorem main :
    (∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k ≤ n / 2 →
      ∃ j : ℕ, (coronaCount n k : ℤ) = A n j) ∧
    (∀ n : ℕ, 3 ≤ n →
      PowerSeries.mk (fun k => A n k) * (1 - X) ^ 2 =
        C ((n : ℤ) - 2) + C (2 ^ (n - 3) - ((n : ℤ) - 2)) * X) ∧
    (∀ k : ℕ,
      PowerSeries.mk (fun m => A (m + 3) k) * ((1 - 2 * X) * (1 - X) ^ 2) =
        C ((k : ℤ) + 1) - C (2 * ((k : ℤ) + 1)) * X + C (k : ℤ) * X ^ 2) := by
  sorry

end OMA.S_oeis_a235804_c2

