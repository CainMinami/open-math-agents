-- corrects: oeis-a138349
import Mathlib

/-!
# OEIS A138349 — USp(4) 的迹矩

采用 https://oeis.org/A138349 的第一条积分公式。特征值为
exp(±ix), exp(±iy) 时，迹为 2 cos x + 2 cos y。Weyl 积分公式给出
归一化 Haar 测度在 [0,π]² 上的特征角密度
(1/2) (2 cos x - 2 cos y)² (2/π sin² x) (2/π sin² y)。

广义 Sato–Tate 猜想为这些矩提供了属 2 曲线的算术解释。
这里计算分布本身的矩，无需假设曲线的等分布结论。
-/

namespace OMA.S_oeis_a138349_c2

open Real

/-- 迹的 k 次幂乘以 Weyl 权重，常数因子 2/π² 在积分外。 -/
noncomputable def integrand (k : ℕ) (x y : ℝ) : ℝ :=
  (2 * cos x + 2 * cos y) ^ k * (2 * cos x - 2 * cos y) ^ 2 *
    sin x ^ 2 * sin y ^ 2

/-- USp(4) 的归一化迹矩，按特征角积分。 -/
noncomputable def a (k : ℕ) : ℝ :=
  (2 / π ^ 2) * ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π, integrand k x y

theorem main : ∀ n : ℕ, a (2 * n + 1) = 0 ∧
    a (2 * n) = (catalan n : ℝ) * catalan (n + 2) - (catalan (n + 1) : ℝ) ^ 2 := by
  sorry

end OMA.S_oeis_a138349_c2
