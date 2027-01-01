-- corrects: mo-282601
import Mathlib

/-!
# 高斯曲率与平均曲率乘积的积分
https://mathoverflow.net/questions/282601 中 Paul Bryan 提出的面积变分解释。

在闭曲面 S 的高斯法向坐标中，三维度量为 dz² + g(z)，S 是 z = 0，
正法向为 ∂z。这里只需曲面附近的度量，允许任意光滑正定的 g(z)。
取形算子为 -∇ν，H 为其迹。令曲面沿法向以初速度 K 运动，
即取法向图 z = t K。证明面积在零时刻的导数为 -∫ K H dS。
这给出瞬时变分，无需假设曲率流在正时间存在。包括任意球面拓扑的情形。
-/

namespace OMA.S_mo_282601_c2
open Set MeasureTheory Manifold
open scoped ContDiff
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Tube := ℝ × Plane

/-- 法向坐标中切向度量的三个独立分量。 -/
structure Patch where
  E : Tube → ℝ
  F : Tube → ℝ
  G : Tube → ℝ

def Patch.det (P : Patch) (q : Tube) : ℝ := P.E q * P.G q - P.F q ^ 2

def Patch.Regular (P : Patch) (q : Tube) : Prop :=
  ContDiffAt ℝ ∞ P.E q ∧ ContDiffAt ℝ ∞ P.F q ∧ ContDiffAt ℝ ∞ P.G q ∧
    0 < P.E q ∧ 0 < P.det q

def du (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x (1, 0)
def dv (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x (0, 1)
def dz (f : Tube → ℝ) (x : Plane) := fderiv ℝ f (0, x) (1, 0)

def det3 (a b c d e f g h i : ℝ) : ℝ :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- 由零截面的第一基本形式按 Brioschi 公式定义内蕴高斯曲率。 -/
def Patch.K (P : Patch) (x : Plane) : ℝ :=
  let E := fun y => P.E (0, y)
  let F := fun y => P.F (0, y)
  let G := fun y => P.G (0, y)
  (det3 (du (dv F) x - dv (dv E) x / 2 - du (du G) x / 2)
      (du E x / 2) (du F x - dv E x / 2)
      (dv F x - du G x / 2) (E x) (F x)
      (dv G x / 2) (F x) (G x) -
    det3 0 (dv E x / 2) (du G x / 2)
      (dv E x / 2) (E x) (F x)
      (du G x / 2) (F x) (G x)) / P.det (0, x) ^ 2

/-- 第二基本形式为 -∂z g / 2，用诱导度量取迹。 -/
def Patch.H (P : Patch) (x : Plane) : ℝ :=
  -(P.G (0, x) * dz P.E x - 2 * P.F (0, x) * dz P.F x + P.E (0, x) * dz P.G x) /
    (2 * P.det (0, x))

/-- 图 z = tV 的诱导度量为 g(tV) + t² dV ⊗ dV，面积密度为其行列式的平方根。 -/
def Patch.density (P : Patch) (V : Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  let q := (t * V x, x)
  Real.sqrt ((P.E q + t ^ 2 * (du V x) ^ 2) * (P.G q + t ^ 2 * (dv V x) ^ 2) -
    (P.F q + t ^ 2 * (du V x * dv V x)) ^ 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

abbrev Field (S : Type) [TopologicalSpace S] [ChartedSpace Plane S] :=
  ℝ → (p : S) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Plane) p)

/-- 通过坐标逆映射的微分拉回同一个全局度量。 -/
def coords (g : Field S) (a : OpenPartialHomeomorph S Plane) : Patch :=
  let v := fun (x w : Plane) =>
    mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) a.symm x ((NormedSpace.fromTangentSpace x).symm w)
  let c := fun (u w : Plane) (q : Tube) =>
    g q.1 (a.symm q.2) (v q.2 u) (v q.2 w)
  ⟨c (1,0) (1,0), c (1,0) (0,1), c (0,1) (0,1)⟩

def IsCollar (g : Field S) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z| < ε →
    (∀ p : S, (∀ u v, g z p u v = g z p v u) ∧ (∀ u, u ≠ 0 → 0 < g z p u u)) ∧
    ∀ a ∈ atlas Plane S, ∀ x ∈ a.target, (coords g a).Regular (z, x)

/-- 用有限个同向坐标图中的可测片分割曲面，每一点恰好计入一次。 -/
structure Division (S : Type) [TopologicalSpace S] [ChartedSpace Plane S] (n : ℕ) where
  chart : Fin n → OpenPartialHomeomorph S Plane
  valid : ∀ i, chart i ∈ atlas Plane S
  oriented : ∀ i j, ∀ x ∈ (chart i).target, (chart i).symm x ∈ (chart j).source →
    0 < LinearMap.det (fderiv ℝ ((chart j) ∘ (chart i).symm) x).toLinearMap
  piece : Fin n → Set Plane
  measurable : ∀ i, MeasurableSet (piece i)
  compact : ∀ i, IsCompact (closure (piece i))
  inside : ∀ i, closure (piece i) ⊆ (chart i).target
  covers : ∀ p : S, ∃! i, p ∈ (chart i).symm '' piece i

variable {n : ℕ}

def graphArea (g : Field S) (D : Division S n) (t : ℝ) : ℝ :=
  ∑ i, ∫ x in D.piece i, (coords g (D.chart i)).density (coords g (D.chart i)).K t x

def integralKH (g : Field S) (D : Division S n) : ℝ :=
  ∑ i, ∫ x in D.piece i, let P := coords g (D.chart i)
                         P.K x * P.H x * Real.sqrt (P.det (0, x))

theorem main :
    ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
      [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S]
      (g : Field S) (_ : IsCollar g) (n : ℕ) (D : Division S n),
      HasDerivAt (graphArea g D) (-integralKH g D) 0 := by sorry

end
end OMA.S_mo_282601_c2
