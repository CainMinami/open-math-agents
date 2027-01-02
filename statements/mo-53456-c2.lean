-- corrects: mo-53456
import Mathlib

/-!
MathOverflow 53456 问能否从不规则奇点给出半径界，并由此得到指数级数的精确半径。
这里取射影直线上仅在无穷远处有极点的秩一方程 dy = P(x)y dx。
若 P 非零，次数为 d，首项系数为 a，则以 z = 1/x 为参数时，
连接形式为 -P(1/z) dz/z²，最高极项为 -a dz/z^(d+2)，不规则度为 d+1。
在任意有限中心 t，局部变量 X = x-t，方程的系数即 taylor t P。

对每个正实数 r 使用闭圆盘的系数收敛判据，故半径不受 ℚ_[p] 离散值群的限制。
断言给出严格的闭圆盘限制 ‖a‖ r^(d+1) < p^(-1/(p-1))，并在 d = 0 时给出逆命题。
最后显式写出 P = 1、t = 0 的解及其收敛判据，包括临界半径处的发散。
来源 https://mathoverflow.net/questions/53456
-/

namespace OMA.S_mo_53456_c2

open Filter Topology

noncomputable def critical (p : ℕ) : ℝ := (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

def convergesOnDisc {p : ℕ} [Fact p.Prime] (f : PowerSeries ℚ_[p]) (r : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ‖PowerSeries.coeff n f‖ * r ^ n) atTop (𝓝 0)

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ (P : Polynomial ℚ_[p]) (t : ℚ_[p]) (f : PowerSeries ℚ_[p]),
      P ≠ 0 → f ≠ 0 →
      PowerSeries.derivative ℚ_[p] f = (Polynomial.taylor t P : PowerSeries ℚ_[p]) * f →
      ∀ r : ℝ, 0 < r →
        (convergesOnDisc f r → ‖P.leadingCoeff‖ * r ^ (P.natDegree + 1) < critical p) ∧
        (P.natDegree = 0 → ‖P.leadingCoeff‖ * r < critical p → convergesOnDisc f r)) ∧
    (PowerSeries.derivative ℚ_[p] (PowerSeries.exp ℚ_[p]) = PowerSeries.exp ℚ_[p] ∧
      ∀ r : ℝ, 0 < r → (convergesOnDisc (PowerSeries.exp ℚ_[p]) r ↔ r < critical p)) := by
  sorry

end OMA.S_mo_53456_c2
