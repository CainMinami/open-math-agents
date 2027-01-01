-- corrects: mo-244123
import Mathlib

/-!
# $L^2$-estimate for an elliptic equation

原题 https://mathoverflow.net/questions/244123
父版由 @bufoproover 形式化。本次修订明确要求流形连通。

设 $(M,g)$ 是维数 $n\ge 3$ 的连通、紧致、无边界光滑黎曼流形，
满足 Hausdorff 和第二可数公理。令 $N=2n/(n-2)$。
固定 $\epsilon>0$ 和光滑实函数 $R,\tau$，其中 $\tau$ 处处为正，
$R$ 处处非负或处处非正。

对每个满足 $\|A\|_{L^2}\ge\epsilon$ 的光滑实函数 $A$ 和每个正的
$C^2$ 解 $\phi$，要求逐点满足
$$-\Delta_g\phi+R\phi+\tau^2\phi^{N-1}=A^2/\phi^{N+1}.$$
是否存在仅依赖 $(M,g),R,\tau,\epsilon$ 的有限常数，
使 $\|A/\phi^N\|_{L^2}$ 一致有界？

这里取 $\Delta_g=\operatorname{div}_g\operatorname{grad}_g$。
两个范数都使用黎曼体积，在度量矩阵为 $G$ 的局部坐标中，
该体积相对 Lebesgue 测度的密度为 $\sqrt{\det G}$。
-/

namespace OMA.S_mo_244123_c2

open MeasureTheory
open scoped Manifold ContDiff BigOperators Matrix

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

noncomputable def metricMatrix (p : M) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let c := chartAt (EuclideanSpace ℝ (Fin n)) p
  let F : EuclideanSpace ℝ (Fin n) → M := fun z => c.symm z
  let dF := mfderiv (𝓡 n) (𝓡 n) F y
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  Matrix.of fun i j => g.inner (F y) (dF (b i)) (dF (b j))

noncomputable def metricDensity (p : M) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (metricMatrix g p y).det

def IsRiemannianVolume [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ p : M,
    let c := chartAt (EuclideanSpace ℝ (Fin n)) p
    Measure.map (fun x : M => c x) (μ.restrict c.source) =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict c.target).withDensity
        (fun y => ENNReal.ofReal (metricDensity g p y))

noncomputable def laplaceBeltrami (f : M → ℝ) (p : M) : ℝ :=
  let c := chartAt (EuclideanSpace ℝ (Fin n)) p
  let y := c p
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun z => f (c.symm z)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let G := metricMatrix g p
  let ρ := metricDensity g p
  (∑ i : Fin n, fderiv ℝ
    (fun z => ρ z * (∑ j : Fin n, ((G z)⁻¹) i j * fderiv ℝ u z (b j)))
    y (b i)) / ρ y

theorem main :
    ∀ [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
      [MeasurableSpace M] [BorelSpace M],
      3 ≤ n →
      ∀ μ : Measure M, IsRiemannianVolume g μ →
      ∀ R τ : M → ℝ,
        ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ R →
        ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ τ →
        (∀ x, 0 < τ x) →
        ((∀ x, 0 ≤ R x) ∨ (∀ x, R x ≤ 0)) →
        ∀ ε : ℝ, 0 < ε →
          let N : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ A : M → ℝ,
              ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ A →
              ENNReal.ofReal ε ≤ eLpNorm A 2 μ →
              ∀ φ : M → ℝ,
                ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) 2 φ →
                (∀ x, 0 < φ x) →
                (∀ x, -laplaceBeltrami g φ x + R x * φ x +
                  (τ x) ^ 2 * Real.rpow (φ x) (N - 1) =
                  (A x) ^ 2 / Real.rpow (φ x) (N + 1)) →
                eLpNorm (fun x => A x / Real.rpow (φ x) N) 2 μ ≤ ENNReal.ofReal C := by
  sorry

end OMA.S_mo_244123_c2
