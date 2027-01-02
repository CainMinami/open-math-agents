-- corrects: mo-500618
import Mathlib

/-!
A sufficient condition for MathOverflow 500618. Allow poles outside arbitrarily
far left regular rectangles [-3R,-R] × [-1,1]. Only the two vertical sides
need a growth estimate, and it may grow linearly in R.
-/
namespace OMA.S_mo_500618_c2

def strip : Set ℂ := {z | z.re ≤ 0 ∧ |z.im| ≤ 1}

def box (R : ℝ) : Set ℂ := {z | |z.re + 2*R| ≤ R ∧ |z.im| ≤ 1}

theorem main : ∀ (f : ℂ → ℂ), MeromorphicOn f strip →
    ∀ C : ℝ, 0 ≤ C →
    (∀ z ∈ strip, z.re = 0 ∨ |z.im| = 1 → ‖f z‖ ≤ C) →
    (∀ A : ℝ, ∃ R : ℝ, A < R ∧ 0 < R ∧
      (∀ z ∈ box R, AnalyticAt ℂ f z) ∧
      (∀ z ∈ box R, |z.re + 2*R| = R → ‖f z‖ ≤ C*R)) →
    ∃ σ : ℕ → ℝ, (∀ n, σ n < 0) ∧ StrictAnti σ ∧
      Filter.Tendsto σ Filter.atTop Filter.atBot ∧
      ∀ n, ∀ z : ℂ, z.re = σ n → |z.im| ≤ 1 → ‖f z‖ ≤ 3*C := by
  sorry

end OMA.S_mo_500618_c2
