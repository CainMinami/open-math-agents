-- corrects: mo-208993
import Mathlib

/-!
# Vafa 的 semi-Ricci-flat 形式

原题 https://mathoverflow.net/questions/208993
采用该题回答所引 Cao–Guenancia–Păun（附 Tosatti 附录），arXiv:1908.08087
第 3 节的定义。归一化使用参考形式在纤维上的体积。问题是水平半正性。

在上半平面的开集 U 上取椭圆曲线族 (τ,z) ↦ τ，按全纯平移
z ↦ z + 2π(m + nτ) 取商。周期比 τ 随基点变化。记 y = Im τ，w = Im z，
z = a + bτ，故 b = w/y。以 4i∂∂̄K 表示实 (1,1) 形式，使其 Hermitian 矩阵
正好是 K 关于 (y,w) 的 Hessian。K 的首项 w²/(2y) 是椭圆半平坦势。
平移只使 K 增加仿射函数，故形式下降到商，两个势之差也下降到商。

在标架 (∂τ + b∂z, ∂z) 中，沿第一方向计算二阶导数时固定 b，
混合项先对 w 求导，再沿 w = by 求导。垂直项为 1/y 时纤维度量正定、
平移不变且 Ricci 平坦。水平提升的平方长度是矩阵的 Schur 补。
-/

namespace OMA.S_mo_208993_c2
open Real
open scoped ContDiff

abbrev Profile := ℝ → ℝ → ℝ

noncomputable def potential (f : Profile) (y w : ℝ) : ℝ :=
  y * ((w / y) ^ 2 / 2 + f y (w / y))

/-- 同一周期格上的势变换律。对格截面 λ = 2π(m + nτ)，d = 2πn。 -/
def Descends (f : Profile) (τ : ℂ) (L : PeriodPair) : Prop :=
  ∀ period ∈ L.lattice, ∀ z : ℂ,
    let d := period.im / τ.im
    potential f τ.im (z + period).im =
      potential f τ.im z.im + d * z.im + τ.im * d ^ 2 / 2

noncomputable def vertical (f : Profile) (y b : ℝ) : ℝ :=
  deriv (deriv (potential f y)) (b * y)

noncomputable def mixed (f : Profile) (y b : ℝ) : ℝ :=
  deriv (fun t => deriv (potential f t) (b * t)) y

noncomputable def baseEntry (f : Profile) (y b : ℝ) : ℝ :=
  deriv (deriv (fun t => potential f t (b * t))) y

def Kahler (f : Profile) (y : ℝ) : Prop :=
  ∀ b : ℝ, 0 < vertical f y b ∧ (mixed f y b) ^ 2 < baseEntry f y b * vertical f y b

/-- φ = K_g − K_f = y(g − f)。在基本平行四边形上，面积因子为 y，
    沿 a 积分只给出常数，归一化等价于下式。 -/
def SemiRicciFlat (f g : Profile) (y : ℝ) : Prop :=
  (∀ b : ℝ, vertical g y b = 1 / y) ∧
  (∫ b in (0 : ℝ)..2 * π, (y * (g y b - f y b)) * (y * vertical f y b)) = 0

noncomputable def horizontal (g : Profile) (y b : ℝ) : ℝ :=
  baseEntry g y b - (mixed g y b) ^ 2 / vertical g y b

/-- 以光滑周期扰动构造一个具有紧椭圆纤维的反例。 -/
theorem main : ∃ (U : Set ℂ) (f g : Profile),
    IsOpen U ∧ Complex.I ∈ U ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) ∧
    (∀ τ ∈ U, 0 < τ.im ∧
      (∃ L : PeriodPair, L.ω₁ = ↑(2 * π) ∧ L.ω₂ = ↑(2 * π) * τ ∧
        CompactSpace (ℂ ⧸ L.lattice) ∧ Descends f τ L ∧ Descends g τ L) ∧
      Kahler f τ.im ∧ SemiRicciFlat f g τ.im) ∧
    (∃ τ ∈ U, ∃ b : ℝ, horizontal g τ.im b < 0) := by sorry

end OMA.S_mo_208993_c2
