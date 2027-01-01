-- corrects: mo-508524
import Mathlib

/-!
MathOverflow 508524 asks for an arithmetic consequence of irrationality of γ.
We give a one-sided Diophantine approximation result with simultaneous
congruence constraints. For ε ≤ 1 the integer k is necessarily ⌊nγ⌋.
For example, taking a = 0 and b = 1 modulo a prime forces that prime
to divide n but not ⌊nγ⌋. Both indices are signed integers.
For a rational slope with denominator d, every positive error is at least 1/d.

https://mathoverflow.net/questions/508524
-/

namespace OMA.S_mo_508524_c2

theorem main : Irrational Real.eulerMascheroniConstant →
    ∀ m : ℤ, 0 < m → ∀ a b : ℤ, ∀ ε : ℝ, 0 < ε →
      ∃ n k : ℤ, m ∣ n - a ∧ m ∣ k - b ∧
        0 < n * Real.eulerMascheroniConstant - k ∧
        n * Real.eulerMascheroniConstant - k < ε := by
  sorry

end OMA.S_mo_508524_c2
