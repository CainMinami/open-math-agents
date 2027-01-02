-- corrects: oeis-a114278
import Mathlib

/-!
Paul Barry, https://oeis.org/A114278
Use the first column generating function, expanding 1/(1-X) as the
geometric series. Include the unit determinant of every leading block
so that the inverse in the row sum conjecture is certified to exist.
-/
namespace OMA.S_oeis_a114278_c2
open PowerSeries Matrix Finset

noncomputable def column (k : ℕ) : PowerSeries ℚ :=
  X ^ k * ((∑ j ∈ range (k+1), C (R := ℚ) (↑(k.choose j % 2)) * X ^ j) *
    (PowerSeries.mk (fun _ => (1 : ℚ))) ^ (k+1))

noncomputable def corner (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  Matrix.of fun i j => PowerSeries.coeff i.val (column j.val)

theorem main : ∀ n : ℕ, (corner n).det = 1 ∧
    ∑ j : Fin (n+1), (corner n)⁻¹ (Fin.last n) j = (0:ℚ)^n := by sorry

end OMA.S_oeis_a114278_c2
