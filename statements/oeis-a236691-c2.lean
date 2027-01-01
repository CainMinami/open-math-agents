-- corrects: oeis-a236691
import Mathlib

/-!
# OEIS A236691 的转移矩阵公式

原题 https://oeis.org/A236691 求边长为 n 的四维盒中全对称立体分拆的计数公式。
对所有 n ≥ 0，下面的公式用 0-1 矩阵 Mₖ 和全 1 向量给出这个计数。

  a(n) = 𝟙ᵀ M_{n-1} ⋯ M₀ 𝟙

矩阵的行和列仅由三维全对称平面分拆（OEIS A005157）编号。
计算右端无需枚举四维分拆，也不使用 a 的任何已知项。

把边长从 k 增大到 k+1 时，新增的点至少有一个坐标等于 k。由全对称性，
只需记录第一坐标为 k 的面 T。把 T 限制到旧三维盒后，它必须包含于旧面 U。
这一包含关系给出矩阵的全部元素。同一个旧面对应的计数可以合并后再推进一层。
-/

namespace OMA.S_oeis_a236691_c2

/-- 盒中向下封闭且在任意坐标置换下不变的点集。 -/
abbrev SymBox (d n : ℕ) :=
  {S : Finset (Fin d → Fin n) //
    (∀ x ∈ S, ∀ y : Fin d → Fin n, (∀ i, y i ≤ x i) → y ∈ S) ∧
    (∀ σ : Equiv.Perm (Fin d), ∀ x ∈ S, (fun i => x (σ i)) ∈ S)}

/-- A236691 的四维计数。 -/
def a (n : ℕ) : ℕ := Fintype.card (SymBox 4 n)

/-- 新面 T 索引行，旧面 U 索引列。相容时矩阵元为 1。 -/
def transfer (k : ℕ) : Matrix (SymBox 3 (k + 1)) (SymBox 3 k) ℕ :=
  Matrix.of fun T U =>
    if ∀ x : Fin 3 → Fin k, (fun i => (x i).castSucc) ∈ T.val → x ∈ U.val
    then 1 else 0

/-- 矩形矩阵乘积 M_{n-1} ⋯ M₀ 作用于初始全 1 列向量，空盒仅有一个状态。 -/
def weights : (n : ℕ) → SymBox 3 n → ℕ
  | 0 => fun _ => 1
  | k + 1 => (transfer k).mulVec (weights k)

/-- 对任意边长 n，a(n) 等于上述矩阵乘积的所有分量之和。 -/
theorem main : ∀ n : ℕ, a n = ∑ T : SymBox 3 n, weights n T := by sorry

end OMA.S_oeis_a236691_c2
