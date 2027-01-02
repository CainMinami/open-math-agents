-- corrects: oeis-a001187
import Mathlib

/-!
# OEIS A001187 与 Cayley 多面体

Beck、Braun 和 Le 的 Conjecture 11 中，图的顶点数与多面体维数相差一的关系印错了。
这里使用 Konvalinka 和 Pak 在 Theorem 1.2 中证明的指标约定。
对 j ≥ 2，维数是 j - 1，图有 j 个带标号顶点。

https://oeis.org/A001187
https://arxiv.org/abs/1103.1070
https://arxiv.org/abs/1108.1905
-/

namespace OMA.S_oeis_a001187_c2

open MeasureTheory
open scoped ENNReal

/-- 首坐标在 [1,b] 中，之后每个坐标在 1 和前一坐标的两倍之间。
取 b = 2 即得 n 维 Cayley 多面体。 -/
def cayley : (n : ℕ) → ℝ → Set (Fin n → ℝ)
  | 0, _ => Set.univ
  | n + 1, b => {x | x 0 ∈ Set.Icc 1 b ∧ (fun i => x i.succ) ∈ cayley n (2 * x 0)}

/-- Cayley 多面体的归一化欧氏体积等于连通标号简单图数。 -/
theorem main : ∀ j : ℕ, 2 ≤ j →
    ((j - 1).factorial : ℝ≥0∞) * volume (cayley (j - 1) 2) =
      (Nat.card {G : SimpleGraph (Fin j) // G.Connected} : ℝ≥0∞) := by
  sorry

end OMA.S_oeis_a001187_c2
