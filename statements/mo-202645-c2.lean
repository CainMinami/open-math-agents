-- corrects: mo-202645
import Mathlib

/-!
MathOverflow 202645 asks what familiar theory explains binary division.
The two-place S-arithmetic lattice is the diagonal copy of ℤ[1/2] in ℝ × ℚ₂.
We give its half-open fundamental domain and the division application.
See Matthew Palmer, Adeles and Ideles, https://www.math.uh.edu/~haynes/files/topgps6.pdf.
The norm ratio encodes ν₂(d) - ν₂(n) = j for nonzero inputs.
-/

namespace OMA.S_mo_202645_c2

def Dyadic (t : ℚ) : Prop := ∃ (k : ℕ) (a : ℤ), t * 2 ^ k = a

theorem main :
    (∀ (x : ℝ) (y : ℚ_[2]), ∃! t : ℚ, Dyadic t ∧
      x - (t : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ ‖y - (t : ℚ_[2])‖ ≤ 1) ∧
    (∀ (n d : ℤ) (j : ℕ), n ≠ 0 → d ≠ 0 → 0 < j →
      ‖(n : ℚ_[2])‖ = (2 : ℝ) ^ j * ‖(d : ℚ_[2])‖ →
      ∃ q r : ℤ, |q| < 2 ^ j ∧
        (r : ℚ) = n + (q : ℚ) / 2 ^ j * d ∧ ‖(r : ℚ_[2])‖ < ‖(d : ℚ_[2])‖) := by
  sorry

end OMA.S_mo_202645_c2
