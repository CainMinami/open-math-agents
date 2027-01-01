-- corrects: mo-253095
import Mathlib

/-!
# 实正交设计的最大行数

https://mathoverflow.net/questions/253095

每个正整数都能唯一写成 n = 2^v u，其中 u 为奇数。
最大行数为 Hurwitz–Radon 数 8 ⌊v/4⌋ + 2^(v mod 4)。
例如 n = 32 时最大行数为 10，故 n/2 + 1 并非一般答案。
-/

namespace OMA.S_mo_253095_c2

/-- 变量下标与符号预先固定，行的 Gram 矩阵恒为 ‖x‖² I。 -/
def Design (n m : ℕ) : Prop :=
  ∃ (s : Fin m → Fin n → Fin n) (σ : Fin m → Fin n → ℤ),
    (∀ i j, σ i j = 1 ∨ σ i j = -1) ∧
    ∀ (x : Fin n → ℝ) (i k : Fin m),
      ∑ j, ((σ i j : ℝ) * x (s i j)) * ((σ k j : ℝ) * x (s k j)) =
        if i = k then ∑ j, x j ^ 2 else 0

theorem main : ∀ v u : ℕ, Odd u →
    IsGreatest {m : ℕ | Design (2 ^ v * u) m} (8 * (v / 4) + 2 ^ (v % 4)) := by sorry

end OMA.S_mo_253095_c2
