-- corrects: oeis-a029577
import Mathlib

/-!
# OEIS A029577 中 Stéphane Rézel 的两条递推猜想

来源 https://oeis.org/A029577 （2019 年 12 月 11 日）
直接统计含至少一个 10-循环的排列。即使有多个这样的循环，每个排列也只计一次。
为在第二条递推中使用有理数除法，将基数嵌入 ℚ。
-/

namespace OMA.S_oeis_a029577_c2

noncomputable def a (n : ℕ) : ℚ :=
  ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => 10 ∈ σ.cycleType).card : ℚ)

/-- 取 S(0) = 0，使递推给出初值 S(1) = 1。 -/
def S : ℕ → ℚ
  | 0 => 0
  | k + 1 => 10 * ((k : ℚ) + 1) * S k - (-1) ^ (k + 1)

theorem main : (∀ n : ℕ, 10 < n → n % 10 ≠ 0 → a n = (n : ℚ) * a (n - 1)) ∧
    (∀ k : ℕ, 1 < k → a (10 * k) = a (10 * k - 1) * S k / S (k - 1)) := by
  sorry

end OMA.S_oeis_a029577_c2
