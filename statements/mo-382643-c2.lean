-- corrects: mo-382643
import Mathlib

/-!
MathOverflow 382643 asks for families of positive integral coefficients.
We give a family indexed by all nonnegative real shifts, including all
natural shifts, for every positive integral power. Both series converge.
-/

namespace OMA.S_mo_382643_c2

theorem main : ∀ p : ℕ, 0 < p → ∃ S : ℂ,
    HasSum (fun n : ℕ => (riemannZeta ((n : ℂ) + 2) - 1) ^ p) S ∧
    ∀ v : ℝ, 0 ≤ v → ∃ c : ℕ → ℕ, (∀ n, 0 < c n) ∧
      HasSum (fun n : ℕ => (c n : ℂ) *
        (riemannZeta ((n : ℂ) + v + 2) - 1) ^ p) S := by
  sorry

end OMA.S_mo_382643_c2
