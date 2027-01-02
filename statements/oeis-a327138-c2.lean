-- corrects: oeis-a327138
import Mathlib

/-!
The bound posted at https://oeis.org/A327138 is interpreted, following
community review, for the local minima in https://oeis.org/A327139.
The value a i represents the entry with one-based index i + 1.
-/
namespace OMA.S_oeis_a327138_c2

def valley (k : ℕ) : Prop :=
  0 < k ∧ Real.cos (2 * (k : ℝ)) > Real.cos (2 * k + 2) ∧
    Real.cos (2 * k + 2) < Real.cos (2 * k + 4)

theorem main : ∃ a : ℕ → ℕ, StrictMono a ∧
    (∀ k, valley k ↔ ∃ i, a i = k) ∧
    ∀ i : ℕ, (207 : ℝ) / 100 < (i + 1 : ℝ) * Real.pi - a i ∧
      (i + 1 : ℝ) * Real.pi - a i < 308 / 100 := by
  sorry

end OMA.S_oeis_a327138_c2
