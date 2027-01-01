-- corrects: mo-145062
import Mathlib

/-!
原题 https://mathoverflow.net/questions/145062 的补充问题要求递推构造去掉
固定根 1 后的系数表。这里用有理系数，按列取关于 w 的多项式，免去整数化的公因子。
先用 Faddeev–LeVerrier 递推生成整张表，再对给定 w 作 Durand–Kerner 同步迭代。
每步都有覆盖全部剩余特征值的后验误差界，无需假定特征值互异或迭代已经收敛。
-/

namespace OMA.S_mo_145062_c2

noncomputable section
open Polynomial Matrix Finset

/-- 原题从 0 到 n 编号的矩阵。 -/
def B (n : ℕ) (w : ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => (w * j.val) ^ i.val / (i.val.factorial : ℂ)

/-- 删去第 0 行和第 0 列，X 表示参数 w。 -/
def core (n : ℕ) : Matrix (Fin n) (Fin n) ℚ[X] :=
  Matrix.of fun i j =>
    (X * C (j.succ.val : ℚ)) ^ i.succ.val * C (i.succ.val.factorial : ℚ)⁻¹

/-- 第 k 步返回降幂排列的第 k 个系数及下一步所需的矩阵。 -/
def sweep (n : ℕ) : ℕ → ℚ[X] × Matrix (Fin n) (Fin n) ℚ[X]
  | 0 => (1, 1)
  | k+1 =>
    let T := (sweep n k).2 * core n
    let c := -T.trace * C ((k : ℚ) + 1)⁻¹
    (c, T + c • 1)

/-- 第 j 列的第 i 个有理系数为 (column n j).coeff i。 -/
def column (n j : ℕ) : ℚ[X] := (sweep n (n-j)).1

/-- 只需一次生成系数表，即可对不同的 w 求值。外层 X 表示谱变量。 -/
def reduced (n : ℕ) (w : ℂ) : ℂ[X] :=
  ∑ j ∈ range (n+1), C (aeval w (column n j)) * X ^ j

/-- 同步迭代的校正量，分母为各节点差的乘积。 -/
def correction {n : ℕ} (w : ℂ) (z : Fin n → ℂ) (i : Fin n) : ℂ :=
  (reduced n w).eval (z i) / ∏ j ∈ univ.erase i, (z i - z j)

def step {n : ℕ} (w : ℂ) (z : Fin n → ℂ) (i : Fin n) : ℂ :=
  z i - correction w z i

theorem main : ∀ (n : ℕ) (w : ℂ),
    (B n w).charpoly = (X - 1) * reduced n w ∧
    (∀ x : ℂ, x ∈ spectrum ℂ (B n w) ↔ x = 1 ∨ (reduced n w).eval x = 0) ∧
    ∀ z : Fin n → ℂ, Function.Injective z →
      ∀ x ∈ spectrum ℂ (B n w), x = 1 ∨
        ∃ i : Fin n, ‖x - step w z i‖ ≤ ((n - 1 : ℕ) : ℝ) * ‖correction w z i‖ := by
  sorry

end
end OMA.S_mo_145062_c2
