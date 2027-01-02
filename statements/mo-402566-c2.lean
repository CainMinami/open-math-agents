-- corrects: mo-402566
import Mathlib

/-!
# 从两个闭黎曼流形的有限低谱求乘积的低谱

来源 https://mathoverflow.net/questions/402566 。选取原题允许的乘积情形。
给定截止值 L，只需各因子截至 L 的标准正交特征函数和相应的变分谱隙。
乘积上的算子按直和度量写成两个偏 Laplace–Beltrami 算子之和。
结论给出每个低特征空间的基，包括不同指标对产生相同特征值的情形。
按重数排列有限表中的和，即可读取落在截止值内的任意前 D 项。
-/

namespace OMA.S_mo_402566_c2

open MeasureTheory Manifold
open scoped ContDiff
noncomputable section

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- 无边界紧光滑流形，附光滑黎曼度量与有限测度。体积条件见 IsVolume。 -/
structure Space where
  X : Type
  [dist : MetricSpace X]
  [compact : CompactSpace X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  dim : ℕ
  [atlas : ChartedSpace (Model dim) X]
  [smooth : IsManifold 𝓘(ℝ, Model dim) ∞ X]
  g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Model dim) ∞ (Model dim)
    (fun x : X => TangentSpace 𝓘(ℝ, Model dim) x)
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  [positive : Measure.IsOpenPosMeasure μ]

namespace Space

variable (M : Space)

instance : MetricSpace M.X := M.dist
instance : CompactSpace M.X := M.compact
instance : MeasurableSpace M.X := M.meas
instance : BorelSpace M.X := M.borel
instance : ChartedSpace (Model M.dim) M.X := M.atlas
instance : IsManifold 𝓘(ℝ, Model M.dim) ∞ M.X := M.smooth
instance : IsFiniteMeasure M.μ := M.finite
instance : Measure.IsOpenPosMeasure M.μ := M.positive

/-- 在以 x 为基点选取的坐标图中拉回度量。 -/
def metric (x : M.X) (z : Model M.dim) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  let ψ := (chartAt (Model M.dim) x).symm
  let v := fun i : Fin M.dim =>
    mfderiv 𝓘(ℝ, Model M.dim) 𝓘(ℝ, Model M.dim) ψ z (EuclideanSpace.single i 1)
  fun i j => M.g.inner (ψ z) (v i) (v j)

def density (x : M.X) (z : Model M.dim) : ℝ := Real.sqrt (M.metric x z).det

def IsVolume : Prop :=
  ∀ (x : M.X) (s : Set M.X), MeasurableSet s → s ⊆ (chartAt (Model M.dim) x).source →
    M.μ s = ∫⁻ z in (chartAt (Model M.dim) x) '' s, ENNReal.ofReal (M.density x z)

def partialD {d : ℕ} (i : Fin d) (f : Model d → ℝ) (z : Model d) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

/-- 非负号约定，局部公式为 - div grad。 -/
def lap (f : M.X → ℝ) (x : M.X) : ℝ :=
  let c := chartAt (Model M.dim) x
  let flux := fun (i : Fin M.dim) (z : Model M.dim) =>
    M.density x z * ∑ j, (M.metric x z)⁻¹ i j * partialD j (f ∘ c.symm) z
  (-(∑ i, partialD i (flux i) (c x)) / M.density x (c x))

def Test (t s : M.X → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, Model M.dim) 𝓘(ℝ, ℝ) ∞ t ∧ Continuous s ∧ s = M.lap t

def pair (f g : M.X → ℝ) : ℝ := ∫ x, f x * g x ∂M.μ

/-- 分布意义下 Δf = a，要求两端均连续。 -/
def Graph (f a : M.X → ℝ) : Prop :=
  Continuous f ∧ Continuous a ∧ ∀ t s, M.Test t s → M.pair f s = M.pair a t

def Eig (r : ℝ) (f : M.X → ℝ) : Prop := M.Graph f (fun x => r * f x)

/-- 因子的已知低谱。最后一条是正交补上的 Rayleigh 商严格大于 L。 -/
structure Low (L : ℝ) (m : ℕ) where
  val : Fin m → ℝ
  vec : Fin m → M.X → ℝ
  bounds : ∀ i, 0 ≤ val i ∧ val i ≤ L
  test : ∀ i, M.Test (vec i) (fun x => val i * vec i x)
  eig : ∀ i, M.Eig (val i) (vec i)
  ortho : ∀ i j, M.pair (vec i) (vec j) = if i = j then 1 else 0
  energy : ∀ f a, M.Graph f a → 0 ≤ M.pair f a
  gap : ∀ f a, M.Graph f a → (∀ i, M.pair f (vec i) = 0) →
    M.pair f a ≤ L * M.pair f f → f = 0

/-- 直和度量的特征方程。a 和 b 分别是两个方向的弱 Laplacian。 -/
def ProductEig (N : Space) (r : ℝ) (u : M.X → N.X → ℝ) : Prop :=
  Continuous (Function.uncurry u) ∧ ∃ a b : M.X → N.X → ℝ,
    Continuous (Function.uncurry a) ∧ Continuous (Function.uncurry b) ∧
    (∀ y, M.Graph (fun x => u x y) (fun x => a x y)) ∧
    (∀ x, N.Graph (u x) (b x)) ∧ ∀ x y, a x y + b x y = r * u x y

end Space

theorem main : ∀ (M N : Space), M.IsVolume → N.IsVolume →
    ∀ (L : ℝ) (m n : ℕ) (A : M.Low L m) (B : N.Low L n) (r : ℝ), r ≤ L →
    ((∃ u, M.ProductEig N r u ∧ u ≠ 0) ↔ ∃ i j, A.val i + B.val j = r) ∧
    ∀ u, M.ProductEig N r u ↔
      ∃! c : Fin m → Fin n → ℝ,
        (∀ i j, A.val i + B.val j ≠ r → c i j = 0) ∧
        ∀ x y, u x y = ∑ i, A.vec i x * ∑ j, c i j * B.vec j y := by
  sorry

end
end OMA.S_mo_402566_c2
