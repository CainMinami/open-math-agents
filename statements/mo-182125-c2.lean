-- corrects: mo-182125
import Mathlib

/-!
MathOverflow 182125 的分块偏正态分布。G 为均值 m、协方差 S 的高斯概率测度，
目标分布相对于 G 的密度为 w/Z。向量 block b i 是第 i 块的指示向量。

频率 t 表示 exp(i ⟪x,t⟫)，系数表乘法对应卷积。第 k 阶将坐标和分块和 z 替换为
k sin(z/k)，并在 [0,1] 上用 k⁴ 次 Bernstein 多项式逼近 u ↦ Φ(a + c k (2u-1))。
gaussianSum 用高斯特征函数逐项求和。因此 Z、均值向量和协方差矩阵各元素均可由
只含一维标准正态 CDF 和初等函数的有限和取极限得到。频率数可能随块数快速增长。
-/
namespace OMA.S_mo_182125_c2
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

abbrev V (p : ℕ) := EuclideanSpace ℝ (Fin p)
abbrev Spectrum (p : ℕ) := AddMonoidAlgebra ℂ (V p)
variable {p n : ℕ}

def Phi (z : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic z)

def block (b : Fin p → Fin n) (i : Fin n) : V p :=
  ∑ j, if b j = i then EuclideanSpace.basisFun (Fin p) ℝ j else 0

def weight (b : Fin p → Fin n) (a c : ℝ) (x : V p) : ℝ :=
  ∏ i, Phi (a + c * ⟪x, block b i⟫)

def scalar (r : ℂ) : Spectrum p := AddMonoidAlgebra.single 0 r

def sine (v : V p) : Spectrum p :=
  (AddMonoidAlgebra.single (-v) 1 - AddMonoidAlgebra.single v 1) * scalar (Complex.I / 2)

def coord (k : ℕ) (j : Fin p) : Spectrum p :=
  scalar k * sine ((k : ℝ)⁻¹ • EuclideanSpace.basisFun (Fin p) ℝ j)

def factor (a c : ℝ) (k : ℕ) (v : V p) : Spectrum p :=
  let u := (1 + sine ((k : ℝ)⁻¹ • v)) * scalar (1 / 2)
  ∑ j : Fin (k^4 + 1),
    scalar (((k^4).choose j : ℂ) *
      (Phi (a + c * (k * (2 * (bernstein.z j : ℝ) - 1))) : ℂ)) *
      u ^ (j : ℕ) * (1 - u) ^ (k^4 - (j : ℕ))

def weightSpectrum (b : Fin p → Fin n) (a c : ℝ) (k : ℕ) : Spectrum p :=
  ∏ i, factor a c k (block b i)

def gaussianSum (m : V p) (S : Matrix (Fin p) (Fin p) ℝ) (f : Spectrum p) : ℝ :=
  (f.coeff.sum fun t r => r * Complex.exp
    ((⟪t, m⟫ : ℂ) * Complex.I - ((t ⬝ᵥ S.mulVec t : ℝ) : ℂ) / 2)).re

theorem main : ∀ {p n : ℕ}, 0 < n → n < p →
    ∀ (b : Fin p → Fin n), Function.Surjective b →
    ∀ (S : Matrix (Fin p) (Fin p) ℝ), S.PosDef → ∀ (a c : ℝ) (m : V p),
    let G := multivariateGaussian m S
    let w := weight b a c
    let Z := ∫ x, w x ∂G
    let μ := fun i : Fin p => (∫ x, x i * w x ∂G) / Z
    let C := fun i j : Fin p => (∫ x, x i * x j * w x ∂G) / Z - μ i * μ j
    let W := weightSpectrum b a c
    let F := gaussianSum m S
    let M := fun k i => F (coord k i * W k) / F (W k)
    let K := fun k i j => F (coord k i * coord k j * W k) / F (W k) - M k i * M k j
    0 < Z ∧ Tendsto (fun k => F (W k)) atTop (𝓝 Z) ∧
      (∀ i : Fin p, Integrable (fun x => x i * w x) G) ∧
      (∀ i j : Fin p, Integrable (fun x => x i * x j * w x) G) ∧
      (∀ i, Tendsto (fun k => M k i) atTop (𝓝 (μ i))) ∧
      (∀ i j, Tendsto (fun k => K k i j) atTop (𝓝 (C i j))) := by sorry

end
end OMA.S_mo_182125_c2
