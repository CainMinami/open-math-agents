-- corrects: mo-73019
import Mathlib

/-!
Tom LaGatta, https://mathoverflow.net/questions/73019 (CC BY-SA).
按单元面积加权，求解有限特征问题，再用 Nyström 延拓逼近前 K 个正特征模态。
每个单元内的点到代表点的距离须小于阈值 δ，例如可用足够细的矩形中点网格。
按变分原理识别前 K 个模态，重根处允许选择正交基。阈值为存在性结论。
有限谱问题中的最后一个不等式是去掉先前模态后的 Rayleigh 上界，
只涉及有限矩阵，可用实对称矩阵的有序谱分解得到。
-/
open MeasureTheory Filter Topology
noncomputable section
namespace OMA.S_mo_73019_c2

abbrev Plane := ℝ × ℝ

structure Box where
  lo : Plane
  hi : Plane
  width : lo.1 < hi.1
  height : lo.2 < hi.2

abbrev D (b : Box) := ↥(Set.Icc b.lo b.hi)
abbrev Test (b : Box) := C(D b, ℝ)
abbrev Form (b : Box) := Test b →L[ℝ] ℝ

/-- 二维 Lebesgue 测度限制在矩形上。 -/
def area (b : Box) : FiniteMeasure (D b) :=
  let μ := (volume : Measure Plane).restrict (Set.Icc b.lo b.hi)
  letI : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact isCompact_Icc.measure_lt_top⟩
  ⟨μ.comap (fun x : D b => (x : Plane)), inferInstance⟩

def areaIntegral (b : Box) : Form b :=
  MeasureTheory.L1.integralCLM.comp (ContinuousMap.toLp 1 (area b : Measure (D b)) ℝ)

def radius (x y : Plane) : ℝ :=
  Real.sqrt ((x.1 - y.1)^2 + (x.2 - y.2)^2)

/-- 在一致范数下对第一变量作三次连续微分，包括对角线。 -/
structure Covariance (b : Box) where
  c : ℝ → ℝ
  compact : ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, c r = 0
  row : Plane → Test b
  radial : ∀ x (y : D b), row x y = c (radius x y)
  smooth : ContDiff ℝ 3 row
  psd : ∀ (n : ℕ) (t : Fin n → D b) (a : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, a i * a j * row (t i) (t j)

variable {b : Box} {K : ℕ}

def action (k : Covariance b) (Q : Form b) (v : Test b) : Test b :=
  ⟨fun x => Q (v * k.row x), Q.continuous.comp
    (continuous_const.mul (k.smooth.continuous.comp continuous_subtype_val))⟩

/-- 至少有 K 个正模态的变分表述。 -/
def HasModes (k : Covariance b) (K : ℕ) : Prop :=
  ∀ (i : Fin K) (g : Fin K → Test b), ∃ v : Test b,
    (∀ j < i, areaIntegral b (g j * v) = 0) ∧
    0 < areaIntegral b (v * action k (areaIntegral b) v)

structure Grid (b : Box) where
  n : ℕ
  node : Fin n → D b
  cell : D b → Fin n
  measurable : Measurable cell
  w : Fin n → ℝ
  weight : ∀ a, w a = ((area b : Measure (D b)).map cell).real {a}
  pos : ∀ a, 0 < w a

def Grid.Fine (g : Grid b) (δ : ℝ) : Prop :=
  ∀ x : D b, dist (g.node (g.cell x)) x < δ

def Grid.pair (g : Grid b) (u v : Fin g.n → ℝ) : ℝ :=
  ∑ a, g.w a * u a * v a

def Grid.lin (g : Grid b) (u : Fin g.n → ℝ) : Form b :=
  ∑ a, (g.w a * u a) • ContinuousMap.evalCLM ℝ (g.node a)

def Grid.quad (g : Grid b) : Form b := g.lin 1

def Grid.mat (g : Grid b) (k : Covariance b) (u : Fin g.n → ℝ) (a : Fin g.n) : ℝ :=
  g.pair u (fun d => k.row (g.node a) (g.node d))

/-- 加权对称特征问题，按特征值从大到小取前 K 个。 -/
structure Solve (k : Covariance b) (K : ℕ) (g : Grid b) where
  θ : Fin K → ℝ
  u : Fin K → Fin g.n → ℝ
  nonneg : ∀ i, 0 ≤ θ i
  orth : ∀ i j, g.pair (u i) (u j) = if i = j then 1 else 0
  eigen : ∀ i a, g.mat k (u i) a = θ i * u i a
  top : ∀ i (z : Fin g.n → ℝ),
    g.pair z (g.mat k z) ≤ θ i * g.pair z z +
      ∑ j ∈ Finset.Iio i, θ j * (g.pair (u j) z)^2

def reconstruct (k : Covariance b) (g : Grid b) (s : Solve k K g) (i : Fin K) : Plane → ℝ :=
  ⇑((s.θ i)⁻¹ • g.lin (s.u i)) ∘ k.row

/-- 连续测试函数上的 Rayleigh 原理给出顺序，包括截断处有重根的情况。 -/
def Leading (k : Covariance b) (lam : Fin K → ℝ) (f : Fin K → Test b) : Prop :=
  (∀ i, 0 < lam i) ∧
  (∀ i j, areaIntegral b (f i * f j) = if i = j then 1 else 0) ∧
  (∀ i, action k (areaIntegral b) (f i) = lam i • f i) ∧
  ∀ i (v : Test b), (∀ j < i, areaIntegral b (f j * v) = 0) →
    areaIntegral b (v * action k (areaIntegral b) v) ≤ lam i * areaIntegral b (v * v)

/-- 零阶为函数值。每阶用一个统一上界控制所有单位球内方向。
二维中 m 阶共有 2^m 个有序偏导数，故加权总和覆盖所有 K 个函数的 C³ 误差。 -/
def TotalErrorBelow (b : Box) (ε : ℝ) (F G : Fin K → Plane → ℝ) : Prop :=
  ∃ e : Fin K → Fin 4 → ℝ,
    (∀ (i : Fin K) (m : Fin 4) (x : D b) (v : Fin m.val → Metric.closedBall (0 : Plane) 1),
      |iteratedFDeriv ℝ m.val (F i) x (fun j => (v j).val) -
       iteratedFDeriv ℝ m.val (G i) x (fun j => (v j).val)| ≤ e i m) ∧
    (∑ i, ∑ m : Fin 4, (2 : ℝ)^m.val * e i m) < ε

theorem main : ∀ (b : Box) (k : Covariance b) (K : ℕ), HasModes k K →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      (∃ g : Grid b, K ≤ g.n ∧ g.Fine δ) ∧
      ∀ g : Grid b, K ≤ g.n → g.Fine δ →
        Nonempty (Solve k K g) ∧ ∀ s : Solve k K g,
          (∀ i, 0 < s.θ i) ∧
          ∃ (lam : Fin K → ℝ) (f : Fin K → Test b) (F : Fin K → Plane → ℝ),
            Leading k lam f ∧ (∀ i, ContDiff ℝ 3 (F i)) ∧
            (∀ i (x : D b), F i x = f i x) ∧
            (∀ i, |s.θ i - lam i| < ε) ∧
            (∀ i, ContDiff ℝ 3 (reconstruct k g s i)) ∧
            TotalErrorBelow b ε (reconstruct k g s) F := by
  sorry

end OMA.S_mo_73019_c2
