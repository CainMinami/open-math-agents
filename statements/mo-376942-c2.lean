-- corrects: mo-376942
import Mathlib

/-!
# 超正序列的参数化

原题 https://mathoverflow.net/questions/376942 。下标从零开始，故 y i 对应原文的 y_{i+1}。
D i n 为从 i 开始的 n 阶连续主子式，按首行展开定义，空行列式为 1。
Ultra 的最后一个条件正是原文 S 的 n+2 阶首主子式按首行展开后的正性
（n = 0 给出严格递减）。一阶条件已由 y 的正性给出。

采用乘积拓扑。参数空间是 Thoma 型递减正序列空间，用局部约束代替总和约束。
等价地，1 / a i - (i+1) 可以是任意非负非递减序列。
-/

namespace OMA.S_mo_376942_c2

noncomputable section

def D (y : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => D y (i+1) (n+1) - y i * D y (i+2) n

def Ultra (y : ℕ → ℝ) : Prop :=
  (∀ i, 0 < y i) ∧ (∀ n, 0 < D y 0 n) ∧
    ∀ i n, y (i+1) * D y (i+3) n < y i * D y (i+2) (n+1)

def Params (a : ℕ → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ a 0 ≤ 1 ∧ ∀ i, a (i+1) ≤ a i * (1 - a (i+1))

def produce (a : ℕ → ℝ) (i : ℕ) : ℝ := a i * (1 - a (i+1))

/-- c ≥ 1 时给出一族例子，c = 1 对应原帖的 Plancherel 序列。 -/
def family (c : ℝ) (i : ℕ) : ℝ := 1 / (c * i + 1)

/-- 局部约束给出同胚。非紧性也排除了原帖所举的紧单纯形（乘积拓扑）。 -/
theorem main :
    (∀ c : ℝ, 1 ≤ c → Ultra (produce (family c))) ∧
    (¬ CompactSpace {y // Ultra y}) ∧
    ∃ e : {a // Params a} ≃ₜ {y // Ultra y}, ∀ a, (e a).val = produce a.val := by
  sorry

end
end OMA.S_mo_376942_c2
