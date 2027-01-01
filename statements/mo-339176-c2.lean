-- corrects: mo-339176
import Mathlib

/-!
MathOverflow 339176, https://mathoverflow.net/questions/339176
用约数和卷积 σ = id * ζ 给出原帖式 (1) 的双向刻画。
范围包括所有 9 的奇倍数，特别包括 36m + 9。
-/

namespace OMA.S_mo_339176_c2

def S (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem main : ∀ n : ℕ, Odd n → 9 ∣ n →
    (4 * S (2 * n / 3) = 3 * S (2 * n / 9) + 2 * (n + S n) ↔ Nat.Perfect n) := by
  sorry

end OMA.S_mo_339176_c2
