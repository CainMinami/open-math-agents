-- corrects: mo-412192
import Mathlib

/-!
# MathOverflow 412192 — j 系数与二次同源的迹

https://mathoverflow.net/questions/412192

把「是否偶然」具体化为给出一个结构性解释。取原题的两个 Fourier 系数 a,b。
证明对每个复数 J，二次同源对应的三个目标 j 值（计重数）之和都是
(J-a)² + 3a - 2b。因此原题的组合就是 J = 0 处的迹。
在该纤维上三个参数都等于 -256，目标值中的立方来自两张映射的零点之差。

这里使用 X₀(2) 的经典有理参数式，源与目标分别是
(t+256)³/t² 和 (t+16)³/t。参见
https://math.stackexchange.com/questions/1984564 。
q 展开独立地用 E₄³/Δ 定义。整个命题在形式级数和代数对应的层面表述。
-/

namespace OMA.S_mo_412192_c2

open PowerSeries

/-- 归一化的 Eisenstein 级数 E₄。 -/
noncomputable def eisenstein4 : PowerSeries ℤ :=
  mk fun n => if n = 0 then 1 else 240 * ∑ d ∈ n.divisors, (d : ℤ) ^ 3

/-- Δ/q 的第 n 项只需要 Euler 乘积中前 n 个因子。 -/
noncomputable def deltaUnit : PowerSeries ℤ :=
  mk fun n => coeff n ((∏ i ∈ Finset.range n, (1 - (X : PowerSeries ℤ) ^ (i + 1))) ^ 24)

/-- 消去单极点后的 q j(q)。 -/
noncomputable def qJ : PowerSeries ℤ :=
  eisenstein4 ^ 3 * invOfUnit deltaUnit 1

/-- 源映射在 J 上的纤维，由 (t+256)³ - J t² 的根给出。 -/
noncomputable def fibre (J : ℂ) : Cubic ℂ :=
  ⟨1, 3 * 256 - J, 3 * 256 ^ 2, 256 ^ 3⟩

noncomputable def targetJ (t : ℂ) : ℂ := (t + 16) ^ 3 / t

/-- 用多重集保留分歧点的重数。 -/
noncomputable def twoNeighbours (J : ℂ) : Multiset ℂ :=
  (fibre J).roots.map targetJ

theorem main :
    let a := coeff 1 qJ
    let b := coeff 2 qJ
    a = 744 ∧ b = 196884 ∧
    (∀ J : ℂ, (twoNeighbours J).sum = (J - a) ^ 2 + 3 * a - 2 * b) ∧
    twoNeighbours 0 = Multiset.replicate 3 (16 * (16 - 1) ^ 3) ∧
    a ^ 2 + 3 * a - 2 * b = 3 * (16 * (16 - 1) ^ 3) ∧
    ∀ p : ℕ, p.Prime → (p ∣ (a ^ 2 + 3 * a - 2 * b).natAbs ↔
      p = 2 ∨ p = 3 ∨ p = 5) := by sorry

end OMA.S_mo_412192_c2
