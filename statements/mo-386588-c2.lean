-- corrects: mo-386588
import Mathlib

/-!
# Ramsey numbers for integers
https://mathoverflow.net/questions/386588

Classify the entire level set of 2 for Erdős's minimum number of colours.
The colouring is restricted to the positive integers below n by the subset condition.
-/
namespace OMA.S_mo_386588_c2

def Can (n r : ℕ) : Prop :=
  ∃ c : ℕ → Fin r, ∀ S : Finset ℕ, S ⊆ Finset.Ico 1 n →
    ∀ b : Fin r, (∀ i ∈ S, c i = b) → ∑ i ∈ S, i ≠ n

theorem main : ∀ n : ℕ, 0 < n →
    (IsLeast {r : ℕ | Can n r} 2 ↔ 3 ≤ n ∧ n ≤ 11) := by sorry

end OMA.S_mo_386588_c2
