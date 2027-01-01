-- corrects: mo-232650
import Mathlib

/-!
# 代数几何中局部紧性的类比

原题 https://mathoverflow.net/questions/232650 （user74564）。
采用 Denis Nardin 和 R. van Dobben de Bruyn 在原帖中提出的解释。
若用复点的通常拓扑来检验类比，则局部有限型已经足够。因而在复代数簇的
范围内，局部紧性不再要求额外的完备性条件。更一般地，复解析空间的
局部零点集模型本身就蕴含局部紧性。

这里在复点上用仿射图和正则过渡描述局部有限型空间。图的坐标环是任意
有限生成 ℂ-代数，图的数目不限，不假定光滑或分离。通常拓扑由各图上
所有坐标函数的逐点拓扑粘合而成。定理还给出 Zariski 局部闭子集的局部紧性。
-/

namespace OMA.S_mo_232650_c2

open Set Topology

/-- 复解析空间的局部拓扑模型，允许开集上的任意族解析方程。 -/
def HasAnalyticCharts (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ (n : ℕ) (U Z : Set (Fin n → ℂ)) (F : Set ((Fin n → ℂ) → ℂ)),
    IsOpen U ∧ (∀ g ∈ F, AnalyticOnNhd ℂ g U) ∧
    Z = {z | z ∈ U ∧ ∀ g ∈ F, g z = 0} ∧
    ∃ e : Z → X, IsOpenEmbedding e ∧ x ∈ range e

/-- 仿射复点上的逐点收敛拓扑。 -/
noncomputable abbrev pointTopology (B : Type) [CommRing B] [Algebra ℂ B] : TopologicalSpace (B →ₐ[ℂ] ℂ) :=
  TopologicalSpace.induced (fun p : B →ₐ[ℂ] ℂ => (p : B → ℂ)) inferInstance

/-- 用主开集给出仿射复点上的 Zariski 开集。 -/
def AffineOpen {B : Type} [CommRing B] [Algebra ℂ B] (U : Set (B →ₐ[ℂ] ℂ)) : Prop :=
  ∀ p ∈ U, ∃ d : B, p d ≠ 0 ∧ ∀ q : B →ₐ[ℂ] ℂ, q d ≠ 0 → q ∈ U

variable {X I : Type} {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
  (c : ∀ i, (A i →ₐ[ℂ] ℂ) → X)

/-- 各仿射图上的 Zariski 开性。 -/
def ZariskiOpen (U : Set X) : Prop := ∀ i, AffineOpen (c i ⁻¹' U)

/-- 重叠部分为开集，每个过渡坐标局部可写成分式。
可将主开集的定义元同时乘入分子与分母来缩小分式的定义域。 -/
def RegularAtlas : Prop :=
  (∀ i, Function.Injective (c i)) ∧
  (∀ x : X, ∃ i, x ∈ range (c i)) ∧
  (∀ i, ZariskiOpen c (range (c i))) ∧
  ∀ i j (p : A i →ₐ[ℂ] ℂ) (q : A j →ₐ[ℂ] ℂ), c i p = c j q →
    ∀ b : A j, ∃ a d : A i, p d ≠ 0 ∧
      ∀ (r : A i →ₐ[ℂ] ℂ) (s : A j →ₐ[ℂ] ℂ), c i r = c j s → r d ≠ 0 →
        s b = r a / r d

/-- 一个集合在通常拓扑中开，当且仅当它在每张仿射图上的原像开。 -/
noncomputable abbrev classicalTopology : TopologicalSpace X :=
  ⨆ i, TopologicalSpace.coinduced (c i) (pointTopology (A i))

theorem main :
    (∀ (X : Type) [TopologicalSpace X], HasAnalyticCharts X → LocallyCompactSpace X) ∧
    (∀ (X I : Type) (A : I → Type) [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
      [∀ i, Algebra.FiniteType ℂ (A i)] (c : ∀ i, (A i →ₐ[ℂ] ℂ) → X), RegularAtlas c →
      letI := classicalTopology c
      HasAnalyticCharts X ∧ LocallyCompactSpace X ∧
      ∀ U V : Set X, ZariskiOpen c U → ZariskiOpen c V → LocallyCompactSpace ↥(U \ V)) := by
  sorry

end OMA.S_mo_232650_c2
