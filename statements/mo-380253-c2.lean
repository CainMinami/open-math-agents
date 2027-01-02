-- corrects: mo-380253
import Mathlib

/-!
# 三叉树 Hankel 行列式与循环对称转置互补平面分拆

原题 https://mathoverflow.net/questions/380253

每一轴用两个 Fin n 表示。inl i 是第 n-i 个位置，inr i 是第 n+1+i 个位置，
故交换两半即为坐标反射。循环对称使最后一轴的下闭性同时给出三轴的下闭性。
-/

namespace OMA.S_mo_380253_c2

def T (m : ℕ) : ℚ := (Nat.choose (3 * m) m : ℚ) / (2 * m + 1)

abbrev Axis (n : ℕ) := Fin n ⊕ Fin n

def pos {n : ℕ} : Axis n → ℕ
  | .inl i => n - i.val
  | .inr i => n + 1 + i.val

/-- (2n)³ 盒内的 Ferrers 图，按顺序要求循环对称、转置互补和向下封闭。 -/
def CSTCPP (n : ℕ) :=
  {P : Axis n → Axis n → Axis n → Prop //
    (∀ i j k, P i j k ↔ P j k i) ∧
    (∀ i j k, P i j k ↔ ¬ P j.swap i.swap k.swap) ∧
    (∀ i j k l, pos l ≤ pos k → P i j k → P i j l)}

theorem main : ∀ n : ℕ,
    (Matrix.of fun i j : Fin n => T (i.val + j.val)).det = (Nat.card (CSTCPP n) : ℚ) := by
  sorry

end OMA.S_mo_380253_c2
