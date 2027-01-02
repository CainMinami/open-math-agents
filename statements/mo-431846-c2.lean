-- corrects: mo-431846
import Mathlib

/-!
# 对称空间的 quandle 对不变算子与调和分析的作用

MathOverflow 431846 的表示论问题。用带基点的传递作用表示 G/G^θ，
基点稳定子恰为固定子群。第一部分对任意群成立，特别包括非紧连通约化
Lie 群。每个点的 quandle 左平移在函数上诱导同一个不变算子代数的
共轭作用，其阶整除 n。第二部分给出紧情形下 quandle 平均算子的谱公式。
F 将 V 实现为 X 上的不可约函数空间，R 为平移拉回，只要求基点处的
对称变换保持这个空间。平均遍历所有中心，特征值为基点算子的归一化迹。
-/

namespace OMA.S_mo_431846_c2

open MeasureTheory

def Invariant {G X : Type} [Group G] [MulAction G X]
    (D : (X → ℂ) →ₗ[ℂ] (X → ℂ)) : Prop :=
  ∀ (g : G) (f : X → ℂ) (y : X), D (fun z => f (g • z)) y = D f (g • y)

abbrev Commutant (G X : Type) [Group G] [MulAction G X] :=
  {D : (X → ℂ) →ₗ[ℂ] (X → ℂ) // Invariant (G := G) D}

theorem main : ∀ (G X : Type) [Group G] [MulAction G X] (θ : MulAut G)
    (n : ℕ), 0 < n → θ ^ n = 1 →
    ∀ (o : X), (∀ x : X, ∃ g : G, g • o = x) →
    (∀ g : G, g • o = o ↔ θ g = g) →
    ∀ (s : X → X → X), (∀ g h : G, s (g • o) (h • o) = (g * θ (g⁻¹ * h)) • o) →
    (∃ Φ : Commutant G X → Commutant G X, Φ^[n] = id ∧
      ∀ D x f y, D.val (fun z => f (s x z)) y = (Φ D).val f (s x y)) ∧
    (∀ [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G]
       [OpensMeasurableSpace G] [CompactSpace G]
       (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
       (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
       [FiniteDimensional ℂ V] [Nontrivial V]
       (F : V →ₗ[ℂ] (X → ℂ)), Function.Injective F →
       ∀ (R : G → V →L[ℂ] V) (S : V →L[ℂ] V),
       Continuous R → Continuous (fun g : G => R g⁻¹) →
       (∀ g v y, F (R g v) y = F v (g • y)) →
       (∀ v y, F (S v) y = F v (s o y)) →
       (∀ W : Submodule ℂ V, (∀ g v, v ∈ W → R g v ∈ W) → W = ⊥ ∨ W = ⊤) →
       ∀ v y, (∫ g : G, F v (s (g • o) y) ∂μ) =
         (LinearMap.trace ℂ V S.toLinearMap / (Module.finrank ℂ V : ℂ)) * F v y) := by
  sorry

end OMA.S_mo_431846_c2
