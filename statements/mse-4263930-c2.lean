-- corrects: mse-4263930
import Mathlib

/-!
https://math.stackexchange.com/questions/4263930
情形（3）和（4）分别将原上界降低至少 2(m + 2^r) 和 m + t。
用加法表达差额，避免自然数减法截断。
-/
namespace OMA.S_mse_4263930_c2

theorem main : ∀ (p k m r t : ℕ),
    Odd (p^k * m^2) → Nat.Perfect (p^k * m^2) →
    Nat.Prime p → p % 4 = 1 → k % 4 = 1 → Nat.Coprime p m →
    2 ≤ r → Odd t → m^2 = p^k + 2^r * t →
    ((2^r < m ∧ m < t) → p^k + 2 * (m + 2^r) ≤ m * (t - 2^r)) ∧
    ((t < m ∧ m < 2^r) → p^k + (m + t) ≤ m * (2^r - t)) := by
  sorry

end OMA.S_mse_4263930_c2
