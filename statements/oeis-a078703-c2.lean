-- corrects: oeis-a078703
import Mathlib

/-!
Arndt’s generating function for https://oeis.org/A078703.
The topology is coefficientwise with rational coefficients.
-/

namespace OMA.S_oeis_a078703_c2

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

def squareWays (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (range n)).filter fun p => p.1 ^ 2 = n + p.2 * (p.2 + 1)

theorem main :
    HasSum (fun i : ℕ => (X : PowerSeries ℚ) ^ ((i + 1) ^ 2) *
      (1 - X ^ (2 * i + 1))⁻¹)
      (PowerSeries.mk fun n => ((squareWays n).card : ℚ)) := by sorry

end OMA.S_oeis_a078703_c2
