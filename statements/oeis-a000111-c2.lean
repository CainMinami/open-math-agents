-- corrects: oeis-a000111
import Mathlib

/-!
# OEIS A000111 的第一个连分式

https://oeis.org/A000111，Sergei N. Gladkovskii，2011–2013。

按指数生成函数的含义，在有理系数形式幂级数环中逐项比较
tan X + sec X 与 1 + X/U(0)。每次截断保留最末层的首项 4k+1。
所有取逆处的常数项均非零。每增加一整层，稳定的系数至少增加四项。
-/

namespace OMA.S_oeis_a000111_c2

open PowerSeries

/-- 正弦、余弦在零点的各阶导数，依次为 (0,1), (1,0), (0,-1), (-1,0), …。 -/
def trigCycle : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | n + 1 => ((trigCycle n).2, -(trigCycle n).1)

noncomputable def sinSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (trigCycle n).1 / (n.factorial : ℚ)

noncomputable def cosSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (trigCycle n).2 / (n.factorial : ℚ)

/-- 从 U(k) 开始展开 n 个完整的四层分式。 -/
noncomputable def Utrunc : ℕ → ℕ → PowerSeries ℚ
  | 0, k => C (4 * (k : ℚ) + 1)
  | n + 1, k =>
    C (4 * (k : ℚ) + 1) - X * (2 - X * (C (4 * (k : ℚ) + 3) +
      X * (2 + X * (Utrunc n (k + 1))⁻¹)⁻¹)⁻¹)⁻¹

theorem main :
    ∀ m n : ℕ, m ≤ 4 * n →
      coeff m (sinSeries * cosSeries⁻¹ + cosSeries⁻¹) =
        coeff m (1 + X * (Utrunc n 0)⁻¹) := by
  sorry

end OMA.S_oeis_a000111_c2
