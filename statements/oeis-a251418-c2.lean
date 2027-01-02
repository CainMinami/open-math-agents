-- corrects: oeis-a251418
import Mathlib

/-!
# A251418 与三角网格支配数
https://oeis.org/A251418 和 https://oeis.org/A251419
沿用 Sudharsan Rajendiran 的 A251419 图定义，单独陈述 Stan Wagon 的猜想。
每边有 n 个顶点。n ≥ 14 时分子为正，故自然数除法恰好表示向下取整。
改编自 https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a251419.lean
Apache-2.0 https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OMA.S_oeis_a251418_c2

/-- The vertices of `TG_n`. -/
def V (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p => p.2 ≤ p.1

/-- `q` equals `p` or is adjacent to `p` in the triangular grid. -/
def closedAdj (p q : ℕ × ℕ) : Prop :=
  ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) ∈
    ({(0, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (1, 1), (-1, -1)} : Finset (ℤ × ℤ))

/-- `D` is a dominating set of `TG_n`. -/
def IsDom (n : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  D ⊆ V n ∧ ∀ v ∈ V n, ∃ u ∈ D, closedAdj v u

/-- A251419(n): the domination number of `TG_n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | ∃ D, IsDom n D ∧ D.card = k}

theorem main : ∀ n : ℕ, 14 ≤ n → a n = (n ^ 2 + 7 * n - 23) / 14 := by sorry

end OMA.S_oeis_a251418_c2
