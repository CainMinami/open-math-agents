-- corrects: mo-496406
import Mathlib

/-!
Distribution of lengths of closed geodesics, https://mathoverflow.net/questions/496406
Credit: @pankajarm
Partial answer: the distribution of lengths in intervals for the basic arithmetic surface, the modular
surface `ℍ / SL(2, ℤ)`. Its closed geodesics correspond to hyperbolic conjugacy classes, and the length is
the least displacement `dist z (γ • z)`. `main` proves:
1. the lengths are exactly the numbers `2 arcosh (t / 2)` with `t ≥ 3` an integer;
2. the number of distinct lengths in `[L, L + δ]` is `2 cosh ((L + δ) / 2) - 2 cosh (L / 2)` up to an error
   of at most 1, and there are at most `e^{T/2}` distinct lengths up to `T`;
3. below every length `ℓ` there is an open interval of size `2 e^{-ℓ/2}` containing no length.
So distinct lengths grow at most like `e^{T/2}`, not like the count `e^T` of geodesics quoted in the question.
The modular surface has a cusp and cone points, so it is not one of the closed surfaces of the question;
closed surfaces, variable curvature, and counts with multiplicity are not treated.
The earlier statement records the trace of a diagonal matrix, a trace gap and inequalities for the
exponential function; the question asks how the lengths are distributed in intervals.
-/

namespace OMA.S_mo_496406_c2

open UpperHalfPlane MatrixGroups

/-- Lengths of closed geodesics of `ℍ / SL(2, ℤ)`: least displacements of hyperbolic elements. -/
def modularLengths : Set ℝ :=
  {l | ∃ γ : SL(2, ℤ), 2 < |γ.1.trace| ∧ IsLeast (Set.range fun z : ℍ => dist z (γ • z)) l}

theorem main :
    modularLengths = {l | ∃ t : ℕ, 3 ≤ t ∧ l = 2 * Real.arcosh (t / 2)} ∧
    (∀ L δ : ℝ, 0 ≤ L → 0 ≤ δ →
      (modularLengths ∩ Set.Icc L (L + δ)).Finite ∧
      |((modularLengths ∩ Set.Icc L (L + δ)).ncard : ℝ)
        - (2 * Real.cosh ((L + δ) / 2) - 2 * Real.cosh (L / 2))| ≤ 1) ∧
    (∀ T : ℝ, (modularLengths ∩ Set.Iic T).Finite ∧
      ((modularLengths ∩ Set.Iic T).ncard : ℝ) ≤ Real.exp (T / 2)) ∧
    (∀ l ∈ modularLengths,
      modularLengths ∩ Set.Ioo (l - 2 * Real.exp (-l / 2)) l = ∅) := by sorry

end OMA.S_mo_496406_c2
