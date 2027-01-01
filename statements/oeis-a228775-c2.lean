-- corrects: oeis-a228775
import Mathlib

/-!
OEIS A228775, https://oeis.org/A228775
The strict next prime after j*n lies at most at (j+1)*n exactly when
the half-open interval contains a prime. The entry lists a(12) = 43.
-/

namespace OMA.S_oeis_a228775_c2

def covered (n j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ j * n < p ∧ p ≤ (j + 1) * n

def lengths (n : ℕ) : Set ℕ :=
  {k | 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → covered n j}

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, IsGreatest (lengths n) k ∧
    (k : ℝ) ≤ (Real.log ((n : ℝ) * (k : ℝ))) ^ 2 := by sorry

end OMA.S_oeis_a228775_c2
