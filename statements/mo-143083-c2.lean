-- corrects: mo-143083
import Mathlib

/-!
# 自旋四维流形上的提升周期

原题 https://mathoverflow.net/questions/143083 中关于任意 G 的断言有反例。
把“模偶整数有定义”表述为实上同调类模 ℤ 的像相等时，拉回后模 2ℤ 的像也相等。
这里用更强的几何条件给出反例。四维环面具有光滑全局标架，从而带有该标架
诱导的自旋结构。用单位四元数对的左右作用描述自旋覆盖，证明其等变性与双层性。

采用空间的单纯模型。源是实际环面的奇异单纯集，靶是标准的
K(ℤ × ℤ, 2) 单纯集，第 n 层为标准 n 单形上的正规化二余循环。
用余循环及相差余边界直接表述 H⁴ 中的相等性。反例取两个万有二类的混合杯积
与零作为零类的两个实提升。在环面的标准立方体分解上，前者拉回后的周期为 1。
这与自旋流形上单个整二类的自杯积为偶数相容。
-/

namespace OMA.S_mo_143083_c2

noncomputable section
open scoped Manifold ContDiff Quaternion
open Bundle

abbrev Torus := (Circle × Circle) × (Circle × Circle)
abbrev Line := EuclideanSpace ℝ (Fin 1)
abbrev Four := (Line × Line) × (Line × Line)
abbrev model := ((𝓡 1).prod (𝓡 1)).prod ((𝓡 1).prod (𝓡 1))

/-- 切丛的光滑全局标架，以单位元处切空间为固定模型。 -/
structure Framing where
  map : ∀ x : Torus, TangentSpace model (1 : Torus) →L[ℝ] TangentSpace model x
  bijective : ∀ x, Function.Bijective (map x)
  smooth : ∀ x : Torus, ContMDiffAt model 𝓘(ℝ, Four →L[ℝ] Four) ∞
    (inTangentCoordinates model model (fun _ : Torus => (1 : Torus)) id map x) x

/-- Spin(4) = Sp(1) × Sp(1)，以左右单位四元数乘法表示 SO(4)。 -/
abbrev Spin4 := ↥(Metric.sphere (0 : ℍ) 1) × ↥(Metric.sphere (0 : ℍ) 1)

def rotate (g : Spin4) (q : ℍ) : ℍ := (g.1 : ℍ) * q * ((g.2 : ℍ)⁻¹)

abbrev Rotation4 := ↥(Set.range rotate)

/-- 在光滑全局标架给出的丛坐标中，从自旋标架到正向正交标架的投影。 -/
def spinProjection (z : Torus × Spin4) : Torus × Rotation4 :=
  (z.1, ⟨rotate z.2, z.2, rfl⟩)

abbrev Identification := ℍ ≃L[ℝ] TangentSpace model (1 : Torus)

/-- 取由 F 和 e 诱导的度量与定向，把投影所得标架写成实际切空间中的向量。 -/
def tangentFrame (F : Framing) (e : Identification) (x : Torus) (g : Spin4) (q : ℍ) :
    TangentSpace model x :=
  F.map x (e ((spinProjection (x, g)).2.val q))

/-- 平凡主 Spin(4) 丛的投影是覆盖映射，作用等变，且每个标架恰有互为相反的两个提升。 -/
def HasFramedSpin : Prop :=
  IsCoveringMap spinProjection ∧
  ∃ (F : Framing) (e : Identification), ∀ (x : Torus) (g : Spin4),
    g ≠ -g ∧
    (∀ h : Spin4, tangentFrame F e x h = tangentFrame F e x g ↔ h = g ∨ h = -g) ∧
    ∀ (h : Spin4) (q : ℍ),
      tangentFrame F e x (g * h) q = tangentFrame F e x g (rotate h q)

abbrev V (n : ℕ) := Fin (n + 1)
abbrev Δ (n : ℕ) := ↥(stdSimplex ℝ (V n))
abbrev Sing (n : ℕ) := C(Δ n, Torus)

def reindex {m n : ℕ} (f : V m →o V n) (s : Sing n) : Sing m :=
  s.comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

/-- K(ℤ²,2) 的 n 单形。非严格递增的三元组补零。 -/
structure K (n : ℕ) where
  val : V n → V n → V n → ℤ × ℤ
  norm : ∀ i j k, ¬ (i < j ∧ j < k) → val i j k = 0
  cocycle : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l →
    val j k l - val i k l + val i j l - val i j k = 0

/-- 从奇异单纯集到 Eilenberg–Mac Lane 空间的单纯映射。
对所有保序映射要求自然性，包括所有面和退化。 -/
structure ClassifyingMap where
  app : ∀ n, Sing n → K n
  natural : ∀ {m n} (f : V m →o V n) (s : Sing n) (i j k : V m),
    (app m (reindex f s)).val i j k = (app n s).val (f i) (f j) (f k)

def skipVertex {n : ℕ} (r : V (n + 1)) : V n →o V (n + 1) :=
  (Fin.succAboveOrderEmb r).toOrderHom

def kFace {n : ℕ} (r : V (n + 1)) (x : K (n + 1)) : K n where
  val i j k := x.val (r.succAbove i) (r.succAbove j) (r.succAbove k)
  norm _ _ _ h := x.norm _ _ _ (fun p => h
    ⟨(Fin.succAboveOrderEmb r).lt_iff_lt.mp p.1, (Fin.succAboveOrderEmb r).lt_iff_lt.mp p.2⟩)
  cocycle _ _ _ _ h₁ h₂ h₃ := x.cocycle _ _ _ _ ((skipVertex r).monotone h₁)
    ((skipVertex r).monotone h₂) ((skipVertex r).monotone h₃)

def Closed4 (u : K 4 → ℝ) : Prop :=
  ∀ x : K 5, u (kFace 0 x) - u (kFace 1 x) + u (kFace 2 x) -
    u (kFace 3 x) + u (kFace 4 x) - u (kFace 5 x) = 0

/-- 两个实四余循环模 pℤ 后代表同一上同调类，即差是一个三余链的余边界。 -/
def SameMod {A B : Type} (p : ℝ) (face : V 4 → B → A) (u v : B → ℝ) : Prop :=
  ∃ b : A → AddCircle p, ∀ x : B, ((u x - v x : ℝ) : AddCircle p) =
    b (face 0 x) - b (face 1 x) + b (face 2 x) - b (face 3 x) + b (face 4 x)

def pull (f : ClassifyingMap) (u : K 4 → ℝ) : Sing 4 → ℝ := u ∘ f.app 4

def sFace {n : ℕ} (r : V (n + 1)) (x : Sing (n + 1)) : Sing n := reindex (skipVertex r) x

def SingularClosed4 (u : Sing 4 → ℝ) : Prop :=
  ∀ x : Sing 5, u (sFace 0 x) - u (sFace 1 x) + u (sFace 2 x) -
    u (sFace 3 x) + u (sFace 4 x) - u (sFace 5 x) = 0

/-- 在带标架的闭四维环面上，混合杯积使模 ℤ 相同的两个提升在拉回后模 2ℤ 不同。 -/
theorem main : CompactSpace Torus ∧ IsManifold model ∞ Torus ∧ HasFramedSpin ∧
    ∃ (f : ClassifyingMap) (u v : K 4 → ℝ), Closed4 u ∧ Closed4 v ∧
      SameMod 1 (@kFace 3) u v ∧
      SingularClosed4 (pull f u) ∧ SingularClosed4 (pull f v) ∧
      SameMod 1 (@sFace 3) (pull f u) (pull f v) ∧
      ¬ SameMod 2 (@sFace 3) (pull f u) (pull f v) := by sorry

end
end OMA.S_mo_143083_c2
