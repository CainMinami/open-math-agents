-- corrects: mo-192070
import Mathlib

/-!
# Sampling from a Manifold
https://mathoverflow.net/questions/192070

从闭连通 Riemannian 流形的独立均匀样本恢复直径。均匀分布取归一化的
n 维 Hausdorff 测度，显式要求其为满支撑概率测度。将 2m 个样本按顺序
配成 m 对，每对只需观测到一条全局最短测地线，也可以同时观测其他测地线。
曲线按局部弧长最短定义，允许重参数化。估计量只用观测到的弧长。
结论给出单侧误差的精确尾概率，底数严格小于一且与样本量和观测规则无关。
-/
namespace OMA.S_mo_192070_c2

open Set MeasureTheory Manifold Bundle
open scoped ENNReal ContDiff


variable (n : ℕ) {M : Type} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]

def joins (x y : M) (γ : ℝ → M) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 γ (Icc 0 1)

def observed (x y : M) (G : Set (ℝ → M)) : Prop :=
  (∀ γ ∈ G, joins n x y γ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        a ≤ b → |a - t| < r → |b - t| < r →
        pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ a b = edist (γ a) (γ b)) ∧
  ∃ γ ∈ G, ∀ η, joins n x y η →
    pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ 0 1 ≤ pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) η 0 1

noncomputable def estimate {m : ℕ} [NeZero m] (G : Fin m → Set (ℝ → M)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    (⨅ γ ∈ G i, pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ 0 1).toReal

theorem main :
    ∀ (n : ℕ) {M : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
      [MeasurableSpace M] [BorelSpace M]
      (μ : Measure M) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ],
      μ = (μH[(n : ℝ)] (univ : Set M))⁻¹ • μH[(n : ℝ)] →
      ∀ ε : ℝ, 0 < ε → ∃ q : ℝ≥0∞, q < 1 ∧
      ∀ (m : ℕ) [NeZero m]
        (G : (Fin m → M × M) → Fin m → Set (ℝ → M)),
        (∀ X i, observed n (X i).1 (X i).2 (G X i)) →
        (∀ X, estimate n (G X) ≤ Metric.diam (univ : Set M)) ∧
        Measure.pi (fun _ : Fin m => μ.prod μ)
          {X | ε ≤ Metric.diam (univ : Set M) - estimate n (G X)} = q ^ m := by sorry

end OMA.S_mo_192070_c2
