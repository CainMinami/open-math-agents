-- corrects: mo-300048
import Mathlib

/-!
曲面三角剖分的充分条件。用正则水平集表示光滑闭曲面，单位外法向用对偶向量表示。
切平面高度的正二次下界保证第二基本形式正定，另要求统一上界和法向覆盖单位球。
判据只比较弦长、每个曲面三角形到其三个顶点的覆盖半径以及曲面的二次界。
例如单位球上的正八面体剖分可取 a = b = 1/2，s = 1，r = 0.95。
-/

namespace OMA.S_mo_300048_c2

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Dual3 := Space →L[ℝ] ℝ

structure Surface (M : Set Space) (a b : ℝ) where
  compact : IsCompact M
  connected : IsConnected M
  f : Space → ℝ
  smooth : ContDiff ℝ ⊤ f
  level : M = {x | f x = 0}
  n : Space → Dual3
  unit : ∀ x ∈ M, ‖n x‖ = 1
  regular : ∀ x ∈ M, ∃ c : ℝ, 0 < c ∧ HasFDerivAt f (c • n x) x
  gauss : ∀ l : Dual3, l ≠ 0 → ∃ x ∈ M, ∃ c : ℝ, 0 < c ∧ l = c • n x
  positive : 0 < a
  upper_pos : 0 < b
  lower : ∀ x ∈ M, ∀ y ∈ M, a * dist x y ^ 2 ≤ n x x - n x y
  upper : ∀ x ∈ M, ∀ y ∈ M, n x x - n x y ≤ b * dist x y ^ 2

variable {V : Type} [Fintype V] [DecidableEq V]

def simplex (s : Finset V) : Set (V → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ i ∉ s, w i = 0}

def Adj (F : Finset (Finset V)) (i j : V) : Prop :=
  i ≠ j ∧ ∃ s ∈ F, i ∈ s ∧ j ∈ s

/-- 重心坐标给出整个复形到曲面的同胚。每条边允许重新参数化为加速度法向的正则曲线。 -/
structure Triangulation {M : Set Space} {a b : ℝ} (S : Surface M a b)
    (p : V → Space) (F : Finset (Finset V)) where
  vertices : ∀ i, ∃ s ∈ F, i ∈ s
  triangles : ∀ s ∈ F, s.card = 3
  injective : Function.Injective p
  onSurface : ∀ i, p i ∈ M
  chart : (V → ℝ) → Space
  realizes : Set.BijOn chart (⋃ s ∈ F, simplex s) M
  continuous : ContinuousOn chart (⋃ s ∈ F, simplex s)
  corners : ∀ i, chart (Pi.single i 1) = p i
  geodesic : ∀ i j, Adj F i j → ∃ γ : ℝ → Space,
    γ 0 = p i ∧ γ 1 = p j ∧ γ '' Set.Icc 0 1 = chart '' simplex {i,j} ∧
    ContDiff ℝ 2 γ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv γ t ≠ 0 ∧
      ∀ v, S.n (γ t) v = 0 → inner ℝ (deriv (deriv γ) t) v = 0

/-- 有限点集的凸包棱恰由仅在两个端点取最大值的非零线性泛函刻画。 -/
def HullEdge (p : V → Space) (i j : V) : Prop :=
  i ≠ j ∧ ∃ l : Dual3, l ≠ 0 ∧ l (p i) = l (p j) ∧
    ∀ k, k ≠ i → k ≠ j → l (p k) < l (p i)

theorem main : ∀ {V : Type} [Fintype V] [DecidableEq V]
    {M : Set Space} {a b : ℝ} (S : Surface M a b)
    (p : V → Space) (F : Finset (Finset V)) (T : Triangulation S p F)
    (s r : ℝ) (hr : 0 ≤ r)
    (separation : ∀ i j, i ≠ j → s ≤ a * dist (p i) (p j) ^ 2)
    (short : ∀ i j, Adj F i j → b * dist (p i) (p j) ^ 2 < 2 * s)
    (cover : ∀ f ∈ F, ∀ w ∈ simplex f, ∃ k ∈ f,
      b * dist (T.chart w) (p k) ^ 2 ≤ a * r ^ 2)
    (gap : ∀ i j, i ≠ j → ¬ Adj F i j → 2 * r < dist (p i) (p j)),
    ∀ i j, Adj F i j ↔ HullEdge p i j := by sorry

end OMA.S_mo_300048_c2
