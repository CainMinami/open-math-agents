-- corrects: oeis-a069972
import Mathlib

/-!
Arndt's generating function for https://oeis.org/A069972.
The series starts at degree one. HasSum asserts convergence of the actual
Lambert summands in the coefficientwise topology.
-/

namespace OMA.S_oeis_a069972_c2

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

def a (n : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 (2 * n), if d ∣ 2 * n ∧ d + 1 ∣ 2 * n then d else 0

def triangular (d : ℕ) : ℕ := d * (d + 1) / 2

noncomputable def term (d : ℕ) : PowerSeries ℚ :=
  if d = 0 then 0 else
    C (d : ℚ) * ((1 - X ^ triangular d)⁻¹ * X ^ triangular d)

theorem main : HasSum term (PowerSeries.mk fun n => (a n : ℚ)) := by sorry

end OMA.S_oeis_a069972_c2
