-- corrects: mo-459641
import Mathlib

/-!
# Lipschitz 边界上的实 Sobolev 空间按常数取商

https://mathoverflow.net/questions/459641

de La Bourdonnaye (1993), p. 370, Lemme 3 及 Proposition 1 后的谱描述
https://www.persee.fr/doc/cras_0764-4442_1993_num_316_4_56959?pageId=T1_370

原文讨论与球面微分同胚的光滑曲面。对题中的 Lipschitz 边界，明确采用弱
Laplace–Beltrami 算子的谱 Sobolev 标度。给定含归一化常数的特征基，
不要求零特征值单重。只去掉全局常数方向。无限面积时非零常数不在 L² 中，
此时不能直接作这个假设。负阶元素用谱系数表示，可以没有 L² 代表。
-/

namespace OMA.S_mo_459641_c2

open MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- 每个边界点附近，沿某个单位向量看，区域为 Lipschitz 图形的上方。
图函数只在垂直于该向量的平面上取值。 -/
def LipschitzDomain (Ω : Set E) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ ∀ x ∈ frontier Ω,
    ∃ (r : ℝ) (a : E) (g : E → ℝ), 0 < r ∧ ‖a‖ = 1 ∧ (∃ K, LipschitzWith K g) ∧ g 0 = 0 ∧
      ∀ y ∈ Metric.ball x r,
        y ∈ Ω ↔ g ((y - x) - ⟪a, y - x⟫ • a) < ⟪a, y - x⟫

def area (Ω : Set E) : Measure E := (μH[2]).restrict (frontier Ω)

abbrev Scalar (Ω : Set E) := Lp ℝ 2 (area Ω)
abbrev FieldL2 (Ω : Set E) := Lp E 2 (area Ω)

/-- 在曲面上沿切向的一阶变化为零的单位法向。 -/
def UnitNormal (Ω : Set E) (ν : E → E) : Prop :=
  AEStronglyMeasurable ν (area Ω) ∧ ∀ᵐ x ∂area Ω, ‖ν x‖ = 1 ∧
    HasFDerivWithinAt (fun _ : E => (0 : ℝ)) (innerSL ℝ (ν x)) (frontier Ω) x

/-- 在 L² × L² 中闭包化光滑函数的限制和切向梯度。 -/
def gradientGraph (Ω : Set E) (ν : E → E) : Set (Scalar Ω × FieldL2 Ω) :=
  closure {p | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ p.1 =ᵐ[area Ω] f ∧
    p.2 =ᵐ[area Ω] fun x => gradient f x - ⟪ν x, gradient f x⟫ • ν x}

/-- 给定曲面上非负 Laplace–Beltrami 算子的实正交归一特征基。
弱特征方程用切向梯度的 Dirichlet 型写出。 -/
structure Spectrum (Ω : Set E) where
  domain : LipschitzDomain Ω
  normal : E → E
  unit : UnitNormal Ω normal
  basis : HilbertBasis ℕ ℝ (Scalar Ω)
  eigen : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ eigen n
  weak : ∀ n, ∃ G : FieldL2 Ω, (basis n, G) ∈ gradientGraph Ω normal ∧
    ∀ p ∈ gradientGraph Ω normal, ⟪G, p.2⟫ = eigen n * ⟪basis n, p.1⟫
  zero : eigen 0 = 0
  scale : ℝ
  scale_pos : 0 < scale
  normalized : ⇑(scale • basis 0) =ᵐ[area Ω] fun _ => (1 : ℝ)

variable {Ω : Set E} (D : Spectrum Ω) (s : ℝ)

/-- 谱 Sobolev 空间，系数乘以 (1 + λₙ)^(s/2) 后平方可和。 -/
def Hs : Submodule ℝ (ℕ → ℝ) where
  carrier := {u | Memℓp (fun n => (1 + D.eigen n) ^ (s / 2) * u n) 2}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, mul_zero]
    exact zero_mem_ℓp'
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add] at *
    exact hu.add hv
  smul_mem' := by
    intro c u hu
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c] at *
    exact hu.const_mul c

/-- Hˢ 的谱范数。 -/
def sobolevNorm (u : Hs D s) : ℝ :=
  ‖(⟨fun n => (1 + D.eigen n) ^ (s / 2) * u.val n, u.property⟩ :
    lp (fun _ : ℕ => ℝ) 2)‖

def coeff (f : Scalar Ω) : ℕ → ℝ := fun n => D.basis.repr f n

/-- 边界上常值 1 的实际 Fourier 系数。 -/
def oneCoeff : ℕ → ℝ := coeff D (D.scale • D.basis 0)

def constants : Submodule ℝ (Hs D s) :=
  (Submodule.span ℝ {oneCoeff D}).comap (Hs D s).subtype

/-- 从 Hˢ(Γ) 到 Hˢ(Γ)/ℝ 的自然投影。 -/
def project : Hs D s →ₗ[ℝ] (Hs D s ⧸ constants D s) := (constants D s).mkQ

/-- 每个商元素对应一整族平移，且有唯一的零均值代表，后者达到商范数。
对具有 L² 代表的元素，等价关系恰为曲面上几乎处处相差一个常数。 -/
theorem main : ∀ Ω : Set E,
    (MemLp (fun _ : E => (1 : ℝ)) 2 (area Ω) ↔ area Ω Set.univ < ⊤) ∧
    ∀ (D : Spectrum Ω) (s : ℝ),
    (∀ u : Hs D s,
      (Hs D s).subtype '' {v | project D s v = project D s u} =
        Set.range (fun c : ℝ => u.val + c • oneCoeff D)) ∧
    (∀ q : Hs D s ⧸ constants D s, ∃! u : Hs D s,
      project D s u = q ∧ u.val 0 = 0 ∧
      ∀ v, project D s v = q → sobolevNorm D s u ≤ sobolevNorm D s v) ∧
    (∀ u v : Hs D s, project D s u = project D s v ↔
      ∀ n : ℕ, n ≠ 0 → u.val n = v.val n) ∧
    (0 ≤ s → ∀ u : Hs D s, ∃ f : Scalar Ω, u.val = coeff D f) ∧
    (∀ (u v : Hs D s) (f g : Scalar Ω), u.val = coeff D f → v.val = coeff D g →
      (project D s u = project D s v ↔ ∃ c : ℝ, ∀ᵐ x ∂area Ω, g x = f x + c)) := by sorry

end
end OMA.S_mo_459641_c2
