-- corrects: mse-4325531
import Mathlib

/-!
https://math.stackexchange.com/questions/4325531

We use the strong measure zero condition from the update. Closed intervals
suffice since taking the closure of a bounded interval preserves its length.
MeasurableSet on ℝ here means Borel, an additional regularity condition.
-/
namespace OMA.S_mse_4325531_c2

open MeasureTheory Set

def StrongMeasureZero (A : Set ℝ) : Prop :=
  ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) →
    ∃ a b : ℕ → ℝ, (∀ n, a n ≤ b n ∧ b n - a n < δ n) ∧
      A ⊆ ⋃ n, Icc (a n) (b n)

theorem main : (∀ A : Set ℝ, StrongMeasureZero A → volume A = 0) ∧
    ∀ A : Set ℝ, MeasurableSet A → (StrongMeasureZero A ↔ A.Countable) := by
  sorry

end OMA.S_mse_4325531_c2
