-- corrects: mo-423399
import Mathlib

/-!
# 非线性扩散的差分修正方程

原题 https://mathoverflow.net/questions/423399 的评论中，提问者接受一维展开及
O(ε³) 截断误差。David Ketcheson 指向 R. J. LeVeque, *Finite Difference Methods
for Ordinary and Partial Differential Equations* (SIAM, 2007), 第 2、3、9 章。
该书给出中心差分截断误差分析的方法。以下分裂格式及其推导是对此方法的应用。

在实线上取空间步长 h，时间步长 k = r h²，r > 0。离散方程令时间后向差分
等于空间差分。直接对 f(c) 用三点格式给出的修正是 +h² (f(c))ₓₓₓₓ / 12。
为得到线性负号项，把 f(c) 写成 (f(c) + c) - c，例如 c³ - c 的自然分解。
前者用五点四阶格式，后者用三点二阶格式。两者都只近似二阶导数。

对任意光滑测试场比较离散残差和连续残差。第二个估计给出修正方程
cₜ = (f(c))ₓₓ - ε² cₓₓₓₓ，ε² = h² / 12 = k / (12r)，局部余项为 O(h⁴)。
这里讨论逐点截断误差，不涉及数值解的稳定性或收敛性。
-/

namespace OMA.S_mo_423399_c2

open Filter Asymptotics
open scoped Topology

noncomputable def threePoint (u : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (u (x + h) - 2 * u x + u (x - h)) / h^2

noncomputable def fivePoint (u : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (4 * threePoint u x h - threePoint u x (2 * h)) / 3

noncomputable def bdf2 (v : ℝ → ℝ) (t k : ℝ) : ℝ :=
  (3 * v t - 4 * v (t - k) + v (t - 2 * k)) / (2 * k)

theorem main : ∀ (f : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t x r : ℝ), 0 < r →
    ContDiff ℝ 6 f → ContDiff ℝ 6 (c t) → ContDiff ℝ 3 (fun s => c s x) →
    let u := c t
    let v := fun s => c s x
    let F := f ∘ u
    ((fun h : ℝ => (bdf2 v t (r * h^2) - threePoint F x h) -
      (deriv v t - (iteratedDeriv 2 F x + h^2 / 12 * iteratedDeriv 4 F x)))
      =O[𝓝[>] 0] (fun h => h^4)) ∧
    ((fun h : ℝ => (bdf2 v t (r * h^2) -
        (fivePoint (F + u) x h - threePoint u x h)) -
      (deriv v t - (iteratedDeriv 2 F x - h^2 / 12 * iteratedDeriv 4 u x)))
      =O[𝓝[>] 0] (fun h => h^4)) := by sorry

end OMA.S_mo_423399_c2
