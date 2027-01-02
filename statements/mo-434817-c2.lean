-- corrects: mo-434817
import Mathlib

/-!
# 不同黎曼度量下的扩散能否通过 Girsanov 换测度比较？
https://mathoverflow.net/questions/434817

采用局部连续半鞅的刻画，时间区间归一化为 [0,1)。在任意确定时刻 s
从当前点所在的坐标图出发，停在离开坐标图之前。坐标增量分解为连续鞅
与连续有限变差漂移。鞅的二次协变差用等分割上的依概率极限定义，
其瞬时协方差矩阵 D 满足 D g = I，即布朗运动的逆度量扩散系数。
允许任意有限变差漂移，因而包括 Laplace–Beltrami 坐标漂移及其 Girsanov 修正。

同一个过程在绝对连续换测度前后可有不同的分解和局部化停时。
结论给出几乎每条路径上所有时刻的障碍，以及新测度下各时刻的分布合起来具有全支撑
时的全局障碍。后一个条件排除了过程不访问的连通分支。
-/

noncomputable section
namespace OMA.S_mo_434817_c2
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

abbrev Coord (n : ℕ) := Fin n → ℝ

def grid (t : ℝ) (k i : ℕ) : ℝ := i * (t / (k + 1))

def covSum (t : ℝ) (k : ℕ) (f h : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    (f (grid t k (i+1)) - f (grid t k i)) * (h (grid t k (i+1)) - h (grid t k i))

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coord n) M]
  [IsManifold 𝓘(ℝ, Coord n) ∞ M]

abbrev MetricField (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coord n) M]
    [IsManifold 𝓘(ℝ, Coord n) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Coord n) ∞ (Coord n)
    (fun y : M => TangentSpace 𝓘(ℝ, Coord n) y)

/-- 将以 c 为中心的坐标基向量转换到 y 的切空间。 -/
def frame (c y : M) (i : Fin n) : TangentSpace 𝓘(ℝ, Coord n) y :=
  tangentCoordChange 𝓘(ℝ, Coord n) c y y (Pi.single i 1)

def gram (g : MetricField n M) (c y : M) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => g.inner y (frame c y i) (frame c y j)

variable {Ω : Type} [m : MeasurableSpace Ω]

/-- s 之后的鞅增量，用相对时间参数化。 -/
def noise (N : Fin n → ℝ → Ω → ℝ) (s : ℝ) (i : Fin n) (w : Ω) (u : ℝ) :=
  N i (s + u) w - N i s w

def coordInc (X : ℝ → Ω → M) (c : M) (s : ℝ) (τ : Ω → ℝ)
    (i : Fin n) (w : Ω) (u : ℝ) :=
  chartAt (Coord n) c (X (min (s + u) (τ w)) w) i - chartAt (Coord n) c (X s w) i

/-- 绝对时间停时 τ 在起点位于图内时严格晚于 s，图外取 s。
A 是鞅增量的二次协变差，参数为从 s 起算的时间。 -/
def LocalSDE (g : MetricField n M) (X : ℝ → Ω → M) (P : Measure Ω)
    (F : Filtration ℝ m) (s : ℝ) (c : M) : Prop :=
  ∃ (τ : Ω → ℝ) (N : Fin n → ℝ → Ω → ℝ) (A : Fin n → Fin n → ℝ → Ω → ℝ),
    IsStoppingTime F (fun w => (τ w : WithTop ℝ)) ∧
    (∀ i, Martingale (N i) F P) ∧
    (∀ i j t, 0 < t → TendstoInMeasure P
      (fun k w => covSum t k (noise N s i w) (noise N s j w)) atTop (A i j t)) ∧
    ∀ᵐ w ∂P,
      (s ≤ τ w ∧ τ w < 1 ∧ (s < τ w ↔ X s w ∈ (chartAt (Coord n) c).source)) ∧
      (∀ i, ContinuousOn (noise N s i w) (Ici 0) ∧
        ContinuousOn (coordInc X c s τ i w - noise N s i w) (Ici 0) ∧
        BoundedVariationOn (coordInc X c s τ i w - noise N s i w) (Ici 0)) ∧
      (∀ i j, A i j 0 w = 0) ∧
      ∀ u : ℝ, 0 ≤ u → s + u < τ w →
        X (s + u) w ∈ (chartAt (Coord n) c).source ∧
        ∃ D : Matrix (Fin n) (Fin n) ℝ, D * gram g c (X (s + u) w) = 1 ∧
          ∀ i j, HasDerivWithinAt (fun r => A i j r w) (D i j) (Ioi u) u

def Diffusion (g : MetricField n M) (X : ℝ → Ω → M) (P : Measure Ω) : Prop :=
  ∃ F : Filtration ℝ m, StronglyAdapted F X ∧
    (∀ᵐ w ∂P, ContinuousOn (fun t => X t w) (Ico 0 1)) ∧
    ∀ s ∈ Ico (0 : ℝ) 1, ∀ c : M, LocalSDE g X P F s c

theorem main : ∀ (d : ℕ) (B : Type) [TopologicalSpace B] [T2Space B]
    [SecondCountableTopology B] [ChartedSpace (Coord d) B] [IsManifold 𝓘(ℝ, Coord d) ∞ B]
    (g h : MetricField d B) (W : Type) [MeasurableSpace W]
    (P Q : Measure W) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ → W → B), Q ≪ P → Diffusion g X P → Diffusion h X Q →
    (∀ᵐ w ∂Q, ∀ s ∈ Ico (0 : ℝ) 1, g.inner (X s w) = h.inner (X s w)) ∧
    ((∀ U : Set B, IsOpen U → U.Nonempty → ∃ s ∈ Ico (0 : ℝ) 1, Q {w | X s w ∈ U} ≠ 0) →
      g.inner = h.inner) := by sorry

end OMA.S_mo_434817_c2
