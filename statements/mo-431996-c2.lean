-- corrects: mo-431996
import Mathlib

/-!
MathOverflow 431996 的一般情形。A、B、C 是任意同阶复半正定矩阵，
不要求 C 与 A、B 交换。实数次幂由连续函数演算定义。
两边都是两个 Hermitian 矩阵乘积的迹，因而是实数。

https://mathoverflow.net/questions/431996
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace OMA.S_mo_431996_c2

theorem main : ∀ (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℂ) (s : ℝ),
    A.PosSemidef → B.PosSemidef → C.PosSemidef → A + B = 1 →
    0 < s → s < 1 →
    (Matrix.trace ((C * A * C) ^ (1 + s) * B)).re ≤
      (Matrix.trace ((C * B * C) ^ s * (C * A * C))).re := by sorry

end OMA.S_mo_431996_c2
