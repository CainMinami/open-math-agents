-- corrects: mo-439135
import Mathlib

/-!
原题 https://mathoverflow.net/questions/439135 询问哪些文献给出了图的球面维数下界。
这里形式化 Reiterman、Rödl 和 Šiňajová 的 Geometrical embeddings of graphs
(1989), §5.4 的半径与独立数下界，参见 https://doi.org/10.1016/0012-365X(89)90142-8
及 https://math.stackexchange.com/a/4257130 。
若图半径为 R，独立数为 α，则任意 d 维实现满足 α ≤ (2R + 1)^d。
对正半径取对数并向上取整即得下述下界，特别地，星图的下界随叶数无界增长。
单顶点图的下界按 Nat.clog 的定义为零。
-/

namespace OMA.S_mo_439135_c2

def Realizable {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (f : V → EuclideanSpace ℝ (Fin d)) (r : ℝ), Function.Injective f ∧ 0 < r ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ dist (f u) (f v) < r)

/-- 所有可实现维数的下确界，空集的下确界为无穷大。 -/
noncomputable def sphericity {V : Type} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ d : ℕ, ⨅ _ : Realizable G d, (d : ℕ∞)

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      (Nat.clog (2 * G.radius.toNat + 1) G.indepNum : ℕ∞) ≤ sphericity G := by
  sorry

end OMA.S_mo_439135_c2
