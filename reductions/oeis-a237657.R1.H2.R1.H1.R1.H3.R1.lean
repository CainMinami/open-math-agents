import OMAReductions.R_oeis_a237657_R1_H2_R1_H1_R1
import Mathlib

/-!
A237657(ii), integrated psi bound, upper band 835 ≤ log t < 1801.

The explicit formula with a finite majorant over zeta zeros, the zero moment
bound and the zero-free region 1 - β ≥ 1/max(30, 9.67 (log|γ| - 2.32)) from
the merged proof of oeis-a240886.R1.H3.R2.H2 (credit @Cameron-Lyons, adapting
@qtyan0721 and @senamakel) give the required bound for every log t ≥ 1100
once the exponential loss is rebalanced: spend 3/4 of the ordinate power and
use the constant 1/330 instead of 1/15000. The proof is H2 below.

Below log t = 1100 the pointwise decay estimate with the moment bound of
exponent 5/4 is too weak at the stationary ordinate log|γ| ≈ 13, so H1 keeps
the band 835 ≤ log t < 1100. It needs a sharper count of zeros by height.
-/

namespace OMA.R_oeis_a237657_R1_H2_R1_H1_R1_H3_R1
open Real MeasureTheory

def H1 : Prop :=
  ∀ t : ℝ, 0 < t → 835 ≤ log t → log t < 1100 →
    (log t)^2 * |(∫ u in (0:ℝ)..t, Chebyshev.psi u) - t^2/2| ≤ t^2*0.0155

def H2 : Prop :=
  ∀ t : ℝ, 0 < t → 1100 ≤ log t →
    (log t)^2 * |(∫ u in (0:ℝ)..t, Chebyshev.psi u) - t^2/2| ≤ t^2*0.0155

theorem main : H1 → H2 → OMA.R_oeis_a237657_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 t ht hl hu
  rcases lt_or_ge (log t) 1100 with h | h
  · exact h1 t ht hl h
  · exact h2 t ht h

end OMA.R_oeis_a237657_R1_H2_R1_H1_R1_H3_R1
