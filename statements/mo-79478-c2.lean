-- corrects: mo-79478
import Mathlib

/-!
# Latent State and Parameter Learning in Kalman Filter
https://mathoverflow.net/questions/79478

本题问同时估计全部未知量能否恢复真值。这里给出一个即使精确执行 Gibbs 更新也
无法恢复的反例族。第一次转移前的状态取零，第一条记录对应第一次带噪声的转移。
取原题允许的 b_H = 0 和正对角 B_H，β 的先验均值任意。

两种精度 u,v 独立服从 Gamma(shape, rate)，对应的方差服从 Inverse Gamma。
β、H 及状态创新由相互独立的标准正态变量生成。观测噪声的协方差为 I/v。
在标准化坐标中，似然中 v^(n*T/2) 这一因子可以并入 v 的 Gamma 密度。
定理给出了合并前后的比例关系，证明了后验可归一化，并验证了以实际参数和
状态为条件的三步 Gibbs 更新保持该后验。

对任何非零真值 a，以 a 为中心、半径为 |a|/2 的区间的后验概率严格小于一半。
这个界对所有样本量和数据成立。选择一个非零载荷作为单位可以同时固定符号与
尺度。该结论不涉及剩余参数的一致性或某段具体采样代码的正确性。
-/

namespace OMA.S_mo_79478_c2
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

structure Prior (n : ℕ) where
  ax : ℝ
  rx : ℝ
  ay : ℝ
  ry : ℝ
  b : ℝ
  B : ℝ
  D : Fin n → ℝ
  hax : 0 < ax
  hrx : 0 < rx
  hay : 0 < ay
  hry : 0 < ry
  hB : 0 < B
  hD : ∀ i, 0 < D i

abbrev Params := ℝ × ℝ × ℝ
abbrev Noise (n T : ℕ) := (Fin n → ℝ) × (Fin T → ℝ)
abbrev Draw (n T : ℕ) := Params × Noise n T

variable {n T : ℕ}

def normals (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

def mixing (p : Prior n) (T : ℕ) : Measure Params :=
  (gammaMeasure p.ax p.rx).prod
    ((gammaMeasure (p.ay + (n : ℝ) * T / 2) p.ry).prod (gaussianReal 0 1))

def base (p : Prior n) (T : ℕ) : Measure (Draw n T) :=
  (mixing p T).prod ((normals n).prod (normals T))

def beta (p : Prior n) (z : Draw n T) : ℝ :=
  p.b + Real.sqrt (p.B / z.1.1) * z.1.2.2

def loading (p : Prior n) (z : Draw n T) (i : Fin n) : ℝ :=
  Real.sqrt (p.D i / z.1.2.1) * z.2.1 i

/-- 用标准化创新表示展开后的标量自回归过程。 -/
def state (p : Prior n) (z : Draw n T) (t : Fin T) : ℝ :=
  ∑ j ∈ Finset.Iic t, beta p z ^ (t.val - j.val) * (z.2.2 j / Real.sqrt z.1.1)

def rss (p : Prior n) (y : Fin T → Fin n → ℝ) (z : Draw n T) : ℝ :=
  ∑ t, ∑ i, (y t i - loading p z i * state p z t)^2

/-- 精度 v 为正时的高斯观测似然，省去与未知量无关的常数。 -/
def likelihood (p : Prior n) (y : Fin T → Fin n → ℝ) (z : Draw n T) : ℝ :=
  z.1.2.1 ^ ((n : ℝ) * T / 2) * Real.exp (-(z.1.2.1 / 2 * rss p y z))

/-- 把精度幂次并入 Gamma 密度后剩余的权重。精度几乎处处为正。 -/
def weight (p : Prior n) (y : Fin T → Fin n → ℝ) (z : Draw n T) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(|z.1.2.1| / 2 * rss p y z)))

def posterior (p : Prior n) (y : Fin T → Fin n → ℝ) : Measure (Draw n T) :=
  let M := (base p T).withDensity (weight p y)
  (M Set.univ)⁻¹ • M

/-- 给定保留的坐标，从完整条件分布重抽。 -/
def refresh {E : Type} [MeasurableSpace E] (P : Measure (Draw n T))
    [IsProbabilityMeasure P] (keep : Draw n T → E) (ν : Measure (Draw n T)) :=
  condDistrib id keep P ∘ₘ (ν.map keep)

/-- 在分布上执行一轮 Gibbs 更新，依次抽取平滑状态路径、两种精度、载荷与演化系数。 -/
def sweep (p : Prior n) (P : Measure (Draw n T)) [IsProbabilityMeasure P]
    (ν : Measure (Draw n T)) : Measure (Draw n T) :=
  let a := refresh P (fun z => (z.1.1, z.1.2.1, beta p z, loading p z)) ν
  let b := refresh P (fun z => (state p z, beta p z, loading p z)) a
  refresh P (fun z => (state p z, z.1.1, z.1.2.1)) b

def Median (P : Measure (Draw n T)) (f : Draw n T → ℝ) (m : ℝ) : Prop :=
  1/2 ≤ P.real {z | f z ≤ m} ∧ 1/2 ≤ P.real {z | m ≤ f z}

/-- 将 H_i 归一化为 1 后的载荷、路径与过程方差。 -/
def anchored (i : Fin n) (H : Fin n → ℝ) (X : Fin T → ℝ) (q : ℝ) :=
  ((fun j => H j / H i), (fun t => H i * X t), (H i)^2 * q)

theorem main :
    ∀ (n T : ℕ) (i : Fin n) (_ : 0 < T) (p : Prior n) (y : Fin T → Fin n → ℝ),
    let P := posterior p y
    ∃ _hp : IsProbabilityMeasure P,
      (∃ C : ℝ, 0 < C ∧ ∀ z : Draw n T, 0 < z.1.2.1 →
        gammaPDFReal p.ay p.ry z.1.2.1 * likelihood p y z =
          C * gammaPDFReal (p.ay + (n : ℝ) * T / 2) p.ry z.1.2.1 * (weight p y z).toReal) ∧
      sweep p P P = P ∧
      (∀ j, (∀ m, Median P (fun z => loading p z j) m ↔ m = 0) ∧
        ∀ a : ℝ, a ≠ 0 → P.real {z | |loading p z j - a| < |a| / 2} < 1/2) ∧
      (∀ t, (∀ m, Median P (fun z => state p z t) m ↔ m = 0) ∧
        ∀ a : ℝ, a ≠ 0 → P.real {z | |state p z t - a| < |a| / 2} < 1/2) ∧
      (∀ᵐ z ∂P, 0 < z.1.1 ∧ 0 < z.1.2.1 ∧ loading p z i ≠ 0) ∧
      (∀ (H : Fin n → ℝ) (X : Fin T → ℝ) (q : ℝ), H i ≠ 0 → 0 < q →
        let A := anchored i H X q
        A.1 i = 1 ∧ 0 < A.2.2 ∧
        (∀ t j, A.1 j * A.2.1 t = H j * X t) ∧
        (∀ c : ℝ, c ≠ 0 →
          anchored i (fun j => H j / c) (fun t => c * X t) (c^2 * q) = A)) := by sorry

end
end OMA.S_mo_79478_c2
