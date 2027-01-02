-- corrects: mo-401078
import Mathlib

/-!
# Large prime factors of n² + 1

Source: https://mathoverflow.net/questions/401078

We give an explicit uniform upper bound for the counting function in the
question. For α = 1 - ε with 0 ≤ ε < 1/2, it is O(ε x + x / log x),
with an absolute constant. The primes may coincide and the cofactor is
unrestricted. No optimality in ε is asserted.
-/

namespace OMA.S_mo_401078_c2

open Classical in

theorem main : ∀ x α : ℝ, 2 ≤ x → 1 / 2 < α →
    (((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x ^ α ≤ (p : ℝ) ∧ x ^ α ≤ (q : ℝ) ∧
        p * q ∣ n ^ 2 + 1).card : ℝ) ≤
    if α ≤ 1 then
      2 * Real.log 4 * x * (1 + (1 - α) * Real.log x) / (α * Real.log x)
    else 0 := by sorry

end OMA.S_mo_401078_c2
