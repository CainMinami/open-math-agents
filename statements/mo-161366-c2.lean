-- corrects: mo-161366
import Mathlib

/-!
Counting local extrema, including boundary points and non-strict extrema.
The flag selects the standard simplex (true) or the affine hyperplane
displayed in the question (false). A point attaining both types counts once.
Source https://mathoverflow.net/questions/161366
-/

namespace OMA.S_mo_161366_c2

def region (n : ℕ) (b : Bool) : Set (Fin n → ℝ) :=
  {x | ∑ i, x i = 1 ∧ (b = true → ∀ i, 0 ≤ x i)}

def quad {n : ℕ} (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, a i j * x i * x j

def extrema {n : ℕ} (a : Fin n → Fin n → ℝ) (b : Bool) :=
  {x ∈ region n b | IsLocalExtrOn (quad a) (region n b) x}

theorem main : ∀ (n : ℕ) (a : Fin n → Fin n → ℝ) (b : Bool),
    (extrema a b).Infinite ∨
    (extrema a b).ncard ≤ (if b then 2 ^ n - 1 else 1) := by sorry

end OMA.S_mo_161366_c2
