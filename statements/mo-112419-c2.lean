-- corrects: mo-112419
import Mathlib

/-!
# 平方分母的 Euler totient 级数

原题 https://mathoverflow.net/questions/112419 要求平方分母级数的解析值。
这里给出只涉及 Gamma 和 Riemann zeta 的绝对收敛积分。
Mathlib 的 mellinInv 3 F x 表示在 s = 3 + it 上对 x^(-s) F(s) 按 dt/(2π) 积分。
取 x = log 2，求和指标 n + 1 遍历所有正整数。
-/

namespace OMA.S_mo_112419_c2

theorem main :
    let F := fun s : ℂ => Complex.Gamma s * (riemannZeta (s - 1) - riemannZeta s) *
      (riemannZeta (s - 1) / riemannZeta s)
    Complex.VerticalIntegrable F 3 ∧
    HasSum (fun n : ℕ => (Nat.totient (n + 1) : ℂ) / (2 ^ (n + 1) - 1) ^ 2)
      (mellinInv 3 F (Real.log 2)) := by sorry

end OMA.S_mo_112419_c2
