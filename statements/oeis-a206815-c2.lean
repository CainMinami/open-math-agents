-- corrects: oeis-a206815
import Mathlib

namespace OMA.S_oeis_a206815_c2

noncomputable section

def X (n : ℕ) : ℝ := n + (Nat.primeCounting n : ℝ)

def Y (n : ℕ) : ℝ := n + ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)

/-- One-based position in the sorted union of both streams starting at index one. -/
def position (t : ℝ) : ℕ :=
  (((X '' Set.Ici 1) ∪ (Y '' Set.Ici 1)) ∩ Set.Iic t).ncard

/-- The first differences of A206815 and A206818, corrected references
A207384 and A207385 in Kimberling's joint ranking conjecture. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    position (X (n+1)) - position (X n) ∈ ({1, 2, 3} : Finset ℕ) ∧
    position (Y (n+1)) - position (Y n) ∈ ({1, 2, 3} : Finset ℕ) := by sorry

end

end OMA.S_oeis_a206815_c2
