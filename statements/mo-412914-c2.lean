-- corrects: mo-412914
import Mathlib

namespace OMA.S_mo_412914_c2

open Finset Filter

/-! We use normalized counting measure on {1, …, n}. The upper count
ranges over primes in (k, n], since without the cutoff it would be infinite.
We give two-sided bounds of matching order for the negative covariance. -/

def X (k : ℕ) : ℝ := Nat.primeCounting k

def Y (n k : ℕ) : ℝ := X n - X k

noncomputable def mean (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range n, f (i + 1)) / n

noncomputable def covariance (n : ℕ) : ℝ :=
  mean n (fun k => (X k - mean n X) * (Y n k - mean n (Y n)))

theorem main : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ᶠ n : ℕ in atTop,
      a * ((n : ℝ) / Real.log n) ^ 2 ≤ -covariance n ∧
      -covariance n ≤ b * ((n : ℝ) / Real.log n) ^ 2 := by
  sorry

end OMA.S_mo_412914_c2
