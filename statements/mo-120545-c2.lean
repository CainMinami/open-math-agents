-- corrects: mo-120545
import Mathlib

/-!
# 任意实系数的倒幂和能否稳定地求出区间内的一个根？

原题 https://mathoverflow.net/questions/120545 允许任意实系数，未承诺变号或单根。
这里考察比速度要求更基本的必要条件。实数输入可按需读到任意精度，
每次返回误差至多为 2⁻ᵏ 的有理数。只要区间内有根，方法就须在有限次读取后
给出一个有理近似值，与某个真实根的距离不超过指定容差。允许自适应选择精度，
不限制运算量，也不要求不同读数给出相同近似值。

任何终止的算法都只读了有限多个精度，故保持这些读数的所有延拓必有相同输出。
下述命题只要求这一性质及前向误差保证。其否定排除了在此模型下对全部原题
输入都有保证的方法，包括比二分更快的方法。它不涉及仅保证小残差的算法。
-/

namespace OMA.S_mo_120545_c2

def Reads {n : ℕ} (q : ℕ → Fin n → ℚ) (v : Fin n → ℝ) : Prop :=
  ∀ k i, |(q k i : ℝ) - v i| ≤ (1 / 2 : ℝ) ^ k

def IsRoot {n : ℕ} (p : ℕ) (a b c : Fin n → ℝ) (l r : ℚ) (x : ℝ) : Prop :=
  x ∈ Set.Icc (l : ℝ) (r : ℝ) ∧ (∀ i, a i + b i * x ≠ 0) ∧
    (∑ i, c i / (a i + b i * x) ^ p) = 0

theorem main :
    ∀ n p : ℕ, 0 < n → 0 < p → ∀ l r ε : ℚ, l < r → 0 < ε →
    ∃ solve : (ℕ → Fin n → ℚ) → (ℕ → Fin n → ℚ) → (ℕ → Fin n → ℚ) → ℚ,
      ∀ (a b c : Fin n → ℝ) (A B C : ℕ → Fin n → ℚ),
        Reads A a → Reads B b → Reads C c → (∃ x, IsRoot p a b c l r x) →
        (∃ x, IsRoot p a b c l r x ∧ |(solve A B C : ℝ) - x| ≤ (ε : ℝ)) ∧
        (∃ N : ℕ, ∀ A' B' C' : ℕ → Fin n → ℚ, (∀ k ≤ N, A' k = A k ∧ B' k = B k ∧ C' k = C k) →
          solve A' B' C' = solve A B C) := by sorry

end OMA.S_mo_120545_c2
