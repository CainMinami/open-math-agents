-- corrects: mo-266152
import Mathlib

/-!
# 单位正方形内随机 Euclidean TSP 的角分布
https://mathoverflow.net/questions/266152

对任意 N = n + 3 个独立均匀点，在所有全局最短的有向巡回排列中等概率选择。
每个标号处的夹角用从前驱射线到后继射线的主辐角表示，负值加 2π 即得
[0,2π) 的表示。0 附近对应折返，±π 附近对应直行。
给出任意 Borel 集合的精确概率公式及密度上界，并证明分布关于 0 对称，
正负两侧各占一半（换到 [0,2π) 后即为 π 的两侧）。
对各标号的概率取平均即为归一化直方图的期望。这里不假设存在极限分布。
-/
namespace OMA.S_mo_266152_c2
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section

abbrev City (n : ℕ) := Fin (n + 3)
abbrev Tour (n : ℕ) := Equiv.Perm (City n)
abbrev Sample (n : ℕ) := City n → ℂ

def square : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Icc 0 1 ×ˢ Icc 0 1)

def iid (m : ℕ) : Measure (Fin m → ℂ) :=
  Measure.pi fun _ => volume.restrict square

variable {n : ℕ}

def before (σ : Tour n) (i : City n) := σ (σ.symm i - 1)
def after (σ : Tour n) (i : City n) := σ (σ.symm i + 1)

def lengthOf (x : Sample n) (σ : Tour n) : ℝ :=
  ∑ p : City n, dist (x (σ p)) (x (σ (p + 1)))

def wins (σ : Tour n) : Set (Sample n) :=
  {x | ∀ τ : Tour n, lengthOf x σ ≤ lengthOf x τ}

def score (σ : Tour n) (x : Sample n) : ℝ≥0∞ :=
  (wins σ).indicator (fun _ => 1) x

/-- 给定点集时，最短巡回在 i 处的有序邻居为 (j,k) 的概率。 -/
def weight (i j k : City n) (x : Sample n) : ℝ≥0∞ :=
  (∑ σ : Tour n, if before σ i = j ∧ after σ i = k then score σ x else 0) /
    (∑ σ : Tour n, score σ x)

def direction (a b : ℂ) : Circle := Circle.exp (b - a).arg

def angle (a b c : ℂ) : ℝ :=
  Complex.arg ((c - a) / (direction a b : ℂ))

def binProb (i : City n) (B : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∑ j : City n, ∑ k : City n,
    B.indicator (fun _ => weight i j k x) (angle (x i) (x j) (x k)) ∂iid (n + 3)

/-- 在第 k 个坐标放入 z，其余坐标取自 y。 -/
def place (k : City n) (y : Fin (n + 2) → ℂ) (z : ℂ) : Sample n :=
  Fin.insertNth (α := fun _ => ℂ) k z y

/-- 从 a 出发，将指向 b 的射线旋转 t，再沿该方向前进 r。 -/
def ray (a b : ℂ) (t r : ℝ) : ℂ :=
  a + (direction a b : ℂ) * Complex.polarCoord.symm (r,t)

def radial (i j k : City n) (y : Fin (n + 2) → ℂ) (t : ℝ) : ℝ≥0∞ :=
  let u := place k y 0
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
    square.indicator (fun z => weight i j k (place k y z)) (ray (u i) (u j) t r)

def density (i : City n) (t : ℝ) : ℝ≥0∞ :=
  ∑ j : City n, ∑ k : City n, ∫⁻ y, radial i j k y t ∂iid (n + 2)

theorem main : ∀ (n : ℕ) (i : City n),
    binProb i univ = 1 ∧
    Measurable (density i) ∧
    (∀ t, density i t ≤ 4 * (↑(n + 3) : ℝ≥0∞)^2) ∧
    (∀ B : Set ℝ, MeasurableSet B →
      binProb i B = ∫⁻ t in B ∩ Ioo (-π) π, density i t) ∧
    (∀ B : Set ℝ, MeasurableSet B →
      binProb i B = binProb i ((fun t => -t) ⁻¹' B)) ∧
    binProb i (Iio 0) = 1 / 2 ∧ binProb i (Ioi 0) = 1 / 2 := by sorry

end
end OMA.S_mo_266152_c2
