-- corrects: mo-451506
import Mathlib

namespace OMA.S_mo_451506_c2

/-- First n regular continued fraction digits, stopping at an exact integer. -/
noncomputable def cfDigits : ℕ → ℝ → List ℤ
  | 0, _ => []
  | n + 1, x => ⌊x⌋ :: (if x = ↑⌊x⌋ then [] else cfDigits n (x - ↑⌊x⌋)⁻¹)

/-- Even unlimited computation on any fixed input length cannot
guarantee a positive number of exact output digits for either operation.
Taking k = n gives the input budget of MathOverflow 451506. -/
theorem main : ∀ op : ℝ → ℝ → ℝ, (op = (· + ·) ∨ op = (· * ·)) →
    ∀ k n : ℕ, 0 < n →
    ¬ ∃ f : List ℤ → List ℤ → List ℤ, ∀ a b : ℝ, 0 < a → 0 < b →
      f (cfDigits k a) (cfDigits k b) = cfDigits n (op a b) := by sorry

end OMA.S_mo_451506_c2
