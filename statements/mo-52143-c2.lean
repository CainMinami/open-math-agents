-- corrects: mo-52143
import Mathlib

/-!
# 单位圆盘上各向异性 Poisson 方程的能量级数解

原题 https://mathoverflow.net/questions/52143/poisson-problem-with-a-scaled-laplacian

对任意平方可积源项给出级数表示。用零延拓将圆盘上的函数放在全平面 L² 中，
源项在圆盘外的值不影响弱方程。以紧支于开圆盘的 C¹ 函数和加权梯度
(√d₁ ∂₁φ, √d₂ ∂₂φ) 的图的闭包刻画 H₀¹，因而边界值取零迹意义。

K 是加权梯度空间，U 从梯度恢复函数。对任一能量正交归一基 b，
解的系数是 -∫ f U(bᵢ)。两个级数分别在能量范数和 L² 中收敛。
最后两项给出零边界弱解的存在与唯一性，并对所有紧支于圆盘的 C² 测试函数
验证原方程的分布形式 ∫ u (d₁ ∂₁₁φ + d₂ ∂₂₂φ) = ∫ f φ。
-/

namespace OMA.S_mo_52143_c2

open MeasureTheory
open scoped RealInnerProductSpace

abbrev Plane := ℝ × ℝ
noncomputable abbrev FieldL2 := Lp ℝ 2 (volume : Measure Plane)
noncomputable abbrev Gradient := WithLp 2 (FieldL2 × FieldL2)

def IsTest (φ : Plane → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ {p : Plane | p.1 ^ 2 + p.2 ^ 2 < 1}

def Represents (d₁ d₂ : ℝ) (φ : Plane → ℝ) (z : Gradient × FieldL2) : Prop :=
  z.2 =ᵐ[volume] φ ∧
  z.1.fst =ᵐ[volume] (fun p => Real.sqrt d₁ * fderiv ℝ φ p (1, 0)) ∧
  z.1.snd =ᵐ[volume] (fun p => Real.sqrt d₂ * fderiv ℝ φ p (0, 1))

def dirichlet (d₁ d₂ : ℝ) : Set (Gradient × FieldL2) :=
  closure {z | ∃ φ, IsTest φ ∧ Represents d₁ d₂ φ z}

def WeakSolution (d₁ d₂ : ℝ) (f : FieldL2) (z : Gradient × FieldL2) : Prop :=
  z ∈ dirichlet d₁ d₂ ∧
    ∀ v ∈ dirichlet d₁ d₂, ⟪z.1, v.1⟫ = -⟪f, v.2⟫

noncomputable def secondPartial (φ : Plane → ℝ) (e p : Plane) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ φ q e) p e

noncomputable def scaledLaplacian (d₁ d₂ : ℝ) (φ : Plane → ℝ) (p : Plane) : ℝ :=
  d₁ * secondPartial φ (1, 0) p + d₂ * secondPartial φ (0, 1) p

theorem main : ∀ d₁ d₂ : ℝ, 0 < d₁ → 0 < d₂ →
    (∀ φ, IsTest φ → ∃ z, Represents d₁ d₂ φ z) ∧
    ∃ (K : Submodule ℝ Gradient) (U : K →L[ℝ] FieldL2),
      (∀ z, z ∈ dirichlet d₁ d₂ ↔ ∃ g : K, z = (g.val, U g)) ∧
      (∃ ι : Type, Countable ι ∧ Nonempty (HilbertBasis ι ℝ K)) ∧
      ∀ (ι : Type) (b : HilbertBasis ι ℝ K) (f : FieldL2),
        ∃ w : K,
          HasSum (fun i => (-⟪f, U (b i)⟫) • b i) w ∧
          HasSum (fun i => (-⟪f, U (b i)⟫) • U (b i)) (U w) ∧
          (∀ z, WeakSolution d₁ d₂ f z ↔ z = (w.val, U w)) ∧
          ∀ φ, IsTest φ → ContDiff ℝ 2 φ →
            (∫ p, (U w) p * scaledLaplacian d₁ d₂ φ p) = ∫ p, f p * φ p := by
  sorry

end OMA.S_mo_52143_c2
