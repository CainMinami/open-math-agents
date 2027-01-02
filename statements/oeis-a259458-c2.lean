-- corrects: oeis-a259458
import Mathlib

/-!
OEIS A259458, https://oeis.org/A259458 (offset zero).
The first i terms of the progression with first term b and difference d
sum to i*b + i*(i-1)*d/2. The product of n+4 such sums is homogeneous
of degree n+4, so extracting d^3 after setting b = 1 gives exactly
the coefficient of b^(n+1) d^3 in the entry's Mathematica program.
Mathar's generating function is interpreted formally over ℚ.
-/
namespace OMA.S_oeis_a259458_c2

open Polynomial

noncomputable def progressionProduct (m : ℕ) : ℚ[X] :=
  ∏ j ∈ Finset.range m, (C ((j : ℚ) + 1) + C (((j : ℚ) + 1) * j / 2) * X)

noncomputable def a (n : ℕ) : ℚ := (progressionProduct (n + 4)).coeff 3

def rf (c : ℚ) (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, (c + (i : ℚ))

theorem main : PowerSeries.mk a =
    PowerSeries.mk (fun n => 18 * rf 5 n ^ 3 / (rf 3 n * (n.factorial : ℚ))) := by
  sorry

end OMA.S_oeis_a259458_c2
