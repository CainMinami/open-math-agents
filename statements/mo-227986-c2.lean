-- corrects: mo-227986
import Mathlib

/-!
MathOverflow 227986（https://mathoverflow.net/questions/227986）。

按原题的「所有 t > 0」理解，常数和指数可依赖维数、区域和边界条件，
在任意有限时间区间上使用同一组参数。这里讨论的是正衰减指数的估计。
若只要求在固定区间上成立且允许常数依赖 T，则是另一个问题。
-/

namespace OMA.S_mo_227986_c2

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

abbrev ScalarL2 (Ω : Set (Space n)) := Lp ℝ 2 (volume.restrict Ω)
abbrev VectorL2 (Ω : Set (Space n)) := Lp (Space n) 2 (volume.restrict Ω)

def Test (Ω : Set (Space n)) (φ : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- 用各方向上的分布导数定义 H¹ 的图。 -/
def WeakGrad (Ω : Set (Space n)) (v : ScalarL2 Ω) (G : VectorL2 Ω) : Prop :=
  ∀ φ, Test Ω φ → ∀ e : Space n,
    (∫ x in Ω, v x * fderiv ℝ φ x e) = -∫ x in Ω, inner ℝ (G x) e * φ x

/-- H¹₀ 的图是紧支撑光滑函数及其梯度在两个 L² 空间乘积中的闭包。 -/
def ZeroTraceGraph (Ω : Set (Space n)) : Set (ScalarL2 Ω × VectorL2 Ω) :=
  closure {p | ∃ φ, Test Ω φ ∧
    (⇑p.1 =ᵐ[volume.restrict Ω] φ) ∧ (⇑p.2 =ᵐ[volume.restrict Ω] gradient φ)}

/-- dirichlet 为真时取 H¹₀，否则取 H¹，后者在变分方程中给出齐次 Neumann 条件。 -/
def InV (Ω : Set (Space n)) (dirichlet : Bool) (v : ScalarL2 Ω) (G : VectorL2 Ω) : Prop :=
  WeakGrad Ω v G ∧ (dirichlet = true → (v, G) ∈ ZeroTraceGraph Ω)

/-- u 取 L² 连续代表，G 是空间弱梯度。对 V 中的每个测试函数，
将弱热方程从 0 到 t 积分。内积均为相应的空间 L² 内积。 -/
def WeakHeat (Ω : Set (Space n)) (dirichlet : Bool) (T : ℝ)
    (u₀ : ScalarL2 Ω) (u : ℝ → ScalarL2 Ω) (G : ℝ → VectorL2 Ω) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧
  MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
  MemLp G 2 (volume.restrict (Ioo 0 T)) ∧
  (∀ᵐ s ∂volume.restrict (Ioo 0 T), InV Ω dirichlet (u s) (G s)) ∧
  ∀ v H, InV Ω dirichlet v H → ∀ t ∈ Icc 0 T,
    inner ℝ (u t) v + (∫ s in Ioc 0 t, inner ℝ (G s) H) = inner ℝ u₀ v

/-- 左边使用扩展实数范数，因而结论也要求解在正时间本质有界。 -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ Ω : Set (Space n),
    IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ dirichlet : Bool, ∃ C γ α : ℝ, 0 < C ∧ 0 < γ ∧ 0 < α ∧
    ∀ T : ℝ, 0 < T → ∀ u₀ : ScalarL2 Ω, MemLp (⇑u₀) ∞ (volume.restrict Ω) →
    ∀ u G, WeakHeat Ω dirichlet T u₀ u G → ∀ t ∈ Ioo 0 T,
      eLpNorm (⇑(u t)) ∞ (volume.restrict Ω) ≤
        ENNReal.ofReal (C * t ^ (-γ) * (eLpNorm (⇑u₀) 1 (volume.restrict Ω)).toReal ^ α) := by
  sorry

end

end OMA.S_mo_227986_c2
