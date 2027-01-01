-- corrects: mo-128197
import Mathlib

/-!
# 连续随机顺序吸附后的最大位移

A.T. 的原题 https://mathoverflow.net/questions/128197 问的是位移。
评审引用的逆向模拟问题见 https://mathoverflow.net/questions/127937 。
最后一项把 Carlo Beenakker 的不可扩展构型判据定量化。

正方形有硬边界，闭圆盘可接触墙，圆盘彼此不得相交。每次从尚可放置的
区域按面积均匀抽样，这就是独立均匀提议直至首次接受的分布。若该区域
面积为零，此步没有成功质量。构型按最新在前排列，达到 N 盘后再归一化。

取平面上任意稠密序列 d。枚举以 d 的点为中心、半边长为正整数倒数
的开正方形。把每个固定盘的圆心投影到方形闭包，检查离它最近的点，
从而筛出全程安全的方形。再把 d 的点投影到墙内作为采样点。第 n 级
用前 n 个方形及前 n 个采样点，取与起点经安全方形连通的采样点中
最远者的位移，无点时取零。图中用最大值范数描述方形，位移和排斥
用欧氏距离。公式仅需有限图上的运算、面积积分和一个单调极限。
-/

open Set MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace OMA.S_mo_128197_c2

abbrev Point := ℝ × ℝ
abbrev Config (N : ℕ) := Fin N → Point

def room (r : ℝ) : Set Point := Icc (r,r) (1-r,1-r)

def sqDist (x y : Point) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2

def coverage (r : ℝ) (N : ℕ) : ℝ := N * Real.pi * r^2

def available {N : ℕ} (r : ℝ) (c : Config N) : Set Point :=
  {x | x ∈ room r ∧ ∀ j, (2*r)^2 < sqDist x (c j)}

def addDisc {N : ℕ} (c : Config N) (x : Point) : Config (N+1) :=
  Fin.cons (α := fun _ => Point) x c

def deposit {N : ℕ} (r : ℝ) (c : Config N) : Measure (Config (N+1)) :=
  (volume (available r c))⁻¹ • (volume.restrict (available r c)).map (addDisc c)

def rsa (r : ℝ) : (N : ℕ) → Measure (Config N)
  | 0 => Measure.dirac (fun _ => (0,0))
  | n+1 => (rsa r n).bind (deposit r)

def law (r : ℝ) (N : ℕ) : Measure (Config N) :=
  (rsa r N univ)⁻¹ • rsa r N

def clearOfOthers {N : ℕ} (r : ℝ) (c : Config N) (i : Fin N) (x : Point) : Prop :=
  ∀ j, j ≠ i → (2*r)^2 < sqDist x (c j)

def free {N : ℕ} (r : ℝ) (c : Config N) (i : Fin N) : Set Point :=
  {x | x ∈ room r ∧ clearOfOthers r c i x}

def displacement (p q : Point) : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (sqDist p q))

def travel {N : ℕ} (r : ℝ) (i : Fin N) (c : Config N) : ℝ≥0∞ :=
  ⨆ q ∈ pathComponentIn (free r c i) (c i), displacement (c i) q

def mean {N : ℕ} (r : ℝ) (f : Fin N → Config N → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i, ∫⁻ c, f i c ∂law r N) / N

def sideRadius (k : ℕ) : ℝ := 1 / ((k.unpair.2 : ℝ) + 1)

def patch (d : ℕ → Point) (k : ℕ) : Set Point := ball (d k.unpair.1) (sideRadius k)

def clip (l u t : ℝ) := max l (min u t)

def sample (d : ℕ → Point) (r : ℝ) (a : ℕ) : Point :=
  (clip r (1-r) (d a).1, clip r (1-r) (d a).2)

def closest (p : Point) (s : ℝ) (x : Point) : Point :=
  (clip (p.1-s) (p.1+s) x.1, clip (p.2-s) (p.2+s) x.2)

def safe {N : ℕ} (d : ℕ → Point) (r : ℝ) (c : Config N) (i : Fin N) (k : ℕ) : Prop :=
  ∀ j, j ≠ i → (2*r)^2 <
    sqDist (closest (d k.unpair.1) (sideRadius k) (c j)) (c j)

inductive Reaches {N : ℕ} (d : ℕ → Point) (n : ℕ) (r : ℝ) (c : Config N)
    (i : Fin N) : Point → Prop where
  | start {k : ℕ} {y : Point} : k < n → safe d r c i k →
      c i ∈ patch d k → y ∈ patch d k → Reaches d n r c i y
  | step {k a : ℕ} {y : Point} : a < n → Reaches d n r c i (sample d r a) →
      sample d r a ∈ room r → k < n → safe d r c i k →
      sample d r a ∈ patch d k → y ∈ patch d k → Reaches d n r c i y

def graphTravel {N : ℕ} (d : ℕ → Point) (n : ℕ) (r : ℝ) (i : Fin N) :
    Config N → ℝ≥0∞ :=
  {c : Config N | c i ∈ room r}.indicator fun c =>
    ⨆ a : Fin n, ⨆ (_ : sample d r a ∈ room r ∧ Reaches d n r c i (sample d r a)),
      displacement (c i) (sample d r a)

def middle : Set Point := Icc (5/12,5/12) (7/12,7/12)

def direct (r : ℝ) (A : Set Point) : ℝ≥0∞ :=
  law r 1 {c | c 0 ∈ A}

def pruned (r : ℝ) (A : Set Point) : ℝ≥0∞ :=
  (law r 2 {c | c 0 ∈ A} + law r 2 {c | c 1 ∈ A}) / 2

theorem main :
    (∀ (r : ℝ) (N : ℕ), 0 < r → 0 < N → coverage r N ≤ 543/1000 →
      0 < rsa r N univ →
      IsProbabilityMeasure (law r N) ∧
      (∀ᵐ c ∂law r N, ∀ i, c i ∈ free r c i) ∧
      (∀ i : Fin N, Measurable (travel r i)) ∧
      0 < mean (N := N) r (travel r) ∧
      mean (N := N) r (travel r) ≤ ENNReal.ofReal (Real.sqrt 2 * (1-2*r)) ∧
      ∀ d : ℕ → Point, DenseRange d →
        Monotone (fun n => mean (N := N) r (graphTravel d n r)) ∧
        mean (N := N) r (travel r) = ⨆ n, mean (N := N) r (graphTravel d n r)) ∧
    (coverage (1/4) 1 < coverage (1/4) 2 ∧ coverage (1/4) 2 ≤ 543/1000 ∧
      0 < rsa (1/4) 1 univ ∧ 0 < rsa (1/4) 2 univ ∧
      direct (1/4) middle = ENNReal.ofReal (1/9) ∧ pruned (1/4) middle = 0) := by sorry

end OMA.S_mo_128197_c2
