-- corrects: mo-476225
import Mathlib

/-!
# 一般 Mahler 型方程的全纯解
原题 https://mathoverflow.net/questions/476225

U 是 g 的开定义域，包含单位圆，允许只给出环形邻域。
方程在 z 与 g z 同属单位圆盘的公共定义域上成立。
V 是二元全纯函数 F 的开定义域，解的相应图像须落在 V 中。
给定公共定义域的任意可数稠密采样集，以下给出全部解的唯一系数表示。
-/

namespace OMA.S_mo_476225_c2

open Set Filter FormalMultilinearSeries
open scoped Topology

def disk : Set ℂ := Metric.ball 0 1

def overlap (U : Set ℂ) (g : ℂ → ℂ) : Set ℂ :=
  {z | z ∈ U ∧ z ∈ disk ∧ g z ∈ disk}

noncomputable def truncSum (a : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * z ^ n

noncomputable def series (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n, a n * z ^ n

/-- 参数检验只用系数、已知函数和定义域。取 V 为全空间时图像条件自动成立。 -/
def admissible (U : Set ℂ) (g : ℂ → ℂ) (V : Set (ℂ × ℂ)) (F : ℂ × ℂ → ℂ)
    (S : Set (overlap U g)) (a : ℕ → ℂ) : Prop :=
  1 ≤ (ofScalars ℂ a).radius ∧
  (∀ z ∈ overlap U g, (z, series a z) ∈ V) ∧
  ∀ z ∈ S, Tendsto (fun N => truncSum a N (g z) - F (z, truncSum a N z)) atTop (𝓝 0)

theorem main :
    ∀ (U : Set ℂ) (g : ℂ → ℂ) (V : Set (ℂ × ℂ)) (F : ℂ × ℂ → ℂ),
    IsOpen U → Metric.sphere (0 : ℂ) 1 ⊆ U → DifferentiableOn ℂ g U →
    MapsTo g (Metric.sphere 0 1) (Metric.sphere 0 1) →
    IsOpen V → DifferentiableOn ℂ F V →
    ∀ S : Set (overlap U g), S.Countable → Dense S →
    ∀ f : ℂ → ℂ,
      (DifferentiableOn ℂ f disk ∧
        ∀ z ∈ overlap U g, (z, f z) ∈ V ∧ f (g z) = F (z, f z)) ↔
      ∃! a : ℕ → ℂ, admissible U g V F S a ∧ EqOn f (series a) disk := by sorry

end OMA.S_mo_476225_c2
