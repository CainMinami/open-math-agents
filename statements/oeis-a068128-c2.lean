-- corrects: oeis-a068128
import Mathlib

/-!
OEIS A068128 第 3 条猜想，目标遍历所有正三角数，按不同的三角数值计数。
https://oeis.org/A068128
-/

namespace OMA.S_oeis_a068128_c2

def triangular (n : ℕ) : ℕ := (n + 1).choose 2

theorem main : ∀ n : ℕ, 0 < n → Set.Infinite
    {t : ℕ | (∃ k : ℕ, t = triangular k) ∧ (Nat.digits 10 t).sum = triangular n} := by
  sorry

end OMA.S_oeis_a068128_c2
