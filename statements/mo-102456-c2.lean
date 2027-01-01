-- corrects: mo-102456
import Mathlib

namespace OMA.S_mo_102456_c2

open Polynomial Function

def segment : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1

/-- As for derivatives of constants, the zero output is allowed. -/
def Confined (p : ℂ[X]) : Prop := p.rootSet ℂ ⊆ segment

noncomputable def applyDiff {N : ℕ} (f : Fin (N+1) → ℂ[X]) (p : ℂ[X]) : ℂ[X] :=
  ∑ j, f j * derivative^[j.val] p

noncomputable def sample (s : Multiset ℚ) : ℂ[X] :=
  (s.map fun (r : ℚ) => X - C (r : ℂ)).prod

noncomputable def point (u : ℚ × ℚ) : ℂ := (u.1 : ℂ) + (u.2 : ℂ) * Complex.I

/-- A countable family of quadratic inequalities on the polynomial coefficients.
Each test compares two linear forms at Gaussian rational points, with no
root finding. The two strict comparisons concern distances to 0 and 1. -/
theorem main :
    ∀ (N : ℕ) (f : Fin (N+1) → ℂ[X]),
      (∀ p : ℂ[X], Confined p → Confined (applyDiff f p)) ↔
      ∀ s : Multiset ℚ, (∀ r ∈ s, r ∈ Set.Icc (0 : ℚ) 1) →
        ∀ u v : ℚ × ℚ, ‖point u‖ < ‖point v‖ → ‖point u - 1‖ < ‖point v - 1‖ →
          ‖(applyDiff f (sample s)).eval (point u)‖ ≤
          ‖(applyDiff f (sample s)).eval (point v)‖ := by sorry

end OMA.S_mo_102456_c2
