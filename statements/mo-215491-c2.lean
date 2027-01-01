-- corrects: mo-215491
import Mathlib

/-!
# Further power series involutions on the unit interval
https://mathoverflow.net/questions/215491

The two root families are expressed using natural powers and the
nonnegative nth root. Distinctness is witnessed inside the interval.
-/

namespace OMA.S_mo_215491_c2

def Further (A : ℝ → ℝ) : Prop :=
  Set.MapsTo A (Set.Icc 0 1) (Set.Icc 0 1) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, A (A x) = x) ∧
  (∃ a : ℕ → ℝ, a 0 = 1 ∧ (∀ k ≥ 1, a k ≤ 0) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, HasSum (fun k => a k * x ^ k) (A x)) ∧
  (∀ p ∈ Set.Ioo (0 : ℝ) 1, ∃ x ∈ Set.Icc (0 : ℝ) 1,
    A x ≠ (1 - x) / (1 - (1 - p) * x)) ∧
  (∀ n : ℕ, 0 < n → ∃ x ∈ Set.Icc (0 : ℝ) 1,
    A x ≠ 1 - (1 - (1 - x) ^ (1 / (n : ℝ))) ^ n) ∧
  (∀ n : ℕ, 0 < n → ∃ x ∈ Set.Icc (0 : ℝ) 1,
    A x ≠ (1 - x ^ n) ^ (1 / (n : ℝ)))

/-- There are continuum many additional solutions. -/
theorem main :
    ∃ F : ℝ → ℝ → ℝ, (∀ t : ℝ, 1 ≤ t → Further (F t)) ∧
      ∀ s t : ℝ, 1 ≤ s → 1 ≤ t → s ≠ t →
        ∃ x ∈ Set.Icc (0 : ℝ) 1, F s x ≠ F t x := by sorry

end OMA.S_mo_215491_c2
