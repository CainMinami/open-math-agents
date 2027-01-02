-- corrects: mo-448610
import Mathlib

/-!
# Sum of roots of unity

对任意正整数 n 和任意复本原 n 次单位根 ε，令 q = ε²，d = n / gcd(n,4)。
若 q^(d²) ≠ 1，原和为零。否则，将下列 d − 1 个二阶矩阵按下标递增的顺序
从左到右相乘，取左上角元素再乘以 gcd(n,4)，即得原和。空积为单位矩阵。
该公式直接给出复数值，保留相位，无需选择平方根的符号。

https://mathoverflow.net/questions/448610
-/

namespace OMA.S_mo_448610_c2

noncomputable def factors (q : ℂ) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.range m).map fun i =>
    !![1 - q⁻¹, q⁻¹; 1 - (q ^ 2) ^ (i + 1), 0]).prod

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ ε : ℂ, IsPrimitiveRoot ε n →
      let q := ε ^ 2
      let d := n / n.gcd 4
      (∑ k ∈ Finset.range n, ε ^ (2 * k ^ 2)) =
        if q ^ (d ^ 2) = 1 then
          (n.gcd 4 : ℂ) * factors q (d - 1) 0 0
        else 0 := by sorry

end OMA.S_mo_448610_c2
