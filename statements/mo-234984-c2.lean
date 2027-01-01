-- corrects: mo-234984
import Mathlib

/-!
MathOverflow 234984 asks for nonzero solutions and methods to characterize them.
We give a local real family parametrized by a fixed point a. The open interval
is invariant, so the differential equation only evaluates the solution inside
its domain. Successive integration from the constant a approximates the solution
with a uniform geometric error bound, including at the endpoints.
-/

namespace OMA.S_mo_234984_c2

noncomputable def picard (a : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => a
  | n + 1 => fun x => a + ∫ t in a..x, picard a n (picard a n t)

theorem main :
    ∀ a ∈ Set.Icc (1/4 : ℝ) (1/2),
      ∃ f : ℝ → ℝ, f a = a ∧
        (∀ x ∈ Set.Ioo (a - 1/4) (a + 1/4),
          0 < f x ∧ f x ∈ Set.Ioo (a - 1/4) (a + 1/4) ∧
          HasDerivAt f (f (f x)) x) ∧
        ∀ n : ℕ, ∀ x ∈ Set.Icc (a - 1/4) (a + 1/4),
          |picard a n x - f x| ≤ (1/2 : ℝ)^n := by
  sorry

end OMA.S_mo_234984_c2
