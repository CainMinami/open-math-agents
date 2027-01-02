-- corrects: oeis-a124352
import Mathlib

/-!
# OEIS A124352 的有向 Hamiltonian 路径计数

原题 https://oeis.org/A124352 ，Colin Barker 的生成函数和递推，以及 R. J. Mathar 的等价递推。
图和路径的定义改编自 @kaceymon 的 open-math-agents/statements/oeis-a307933.lean
（Apache-2.0）。这里直接计数有序端点和从起点到终点的 Hamiltonian 游走，反向路径单独计入。
-/

namespace OMA.S_oeis_a124352_c2

open SimpleGraph PowerSeries

/-- 两层顶点交替编号，差为 ±2 的边在同一层，差为 ±1 的边连接两层。 -/
abbrev antiprism (n : ℕ) : SimpleGraph (ZMod (2 * n)) := circulantGraph {1, 2}

/-- 有向路径以起点、终点和恰好访问每个顶点一次的游走表示。 -/
def hamPaths (n : ℕ) : Set (Σ u v : ZMod (2 * n), (antiprism n).Walk u v) :=
  {p | p.2.2.IsHamiltonian}

noncomputable def a (n : ℕ) : ℕ := (hamPaths n).ncard

/-- OEIS 从 n = 3 起编号，生成函数中更低次项系数均为零。 -/
noncomputable def A : PowerSeries ℚ := PowerSeries.mk fun n => if 3 ≤ n then (a n : ℚ) else 0

/-- 分母的常数项为 1，故可在形式幂级数环中将分母乘到等式左侧。 -/
theorem main :
    A * ((1 - X) ^ 3 * (1 - X - 2 * X ^ 2 - X ^ 3) ^ 2) =
      4 * X ^ 3 * (60 - 96 * X - 60 * X ^ 2 + 84 * X ^ 3 + 61 * X ^ 4 - 73 * X ^ 5 - 41 * X ^ 6 +
        15 * X ^ 7 + 14 * X ^ 8) ∧
    (∀ n : ℕ, 11 < n →
      (a n : ℤ) = 5 * a (n - 1) - 6 * a (n - 2) - 4 * a (n - 3) + 7 * a (n - 4) + 5 * a (n - 5) -
        5 * a (n - 6) - 3 * a (n - 7) + a (n - 8) + a (n - 9)) ∧
    ∀ n : ℕ, 9 ≤ n →
      (a n : ℤ) = 2 * a (n - 1) + 3 * a (n - 2) - 2 * a (n - 3) - 6 * a (n - 4) -
        4 * a (n - 5) - a (n - 6) + 672 * (n : ℤ) - 1376 - 72 * (n : ℤ) ^ 2 := by
  sorry

end OMA.S_oeis_a124352_c2
