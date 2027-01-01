-- corrects: mo-55909
import Mathlib

/-!
# Hamilton 系统的 Fourier 变形量子化

原题 https://mathoverflow.net/questions/55909 询问量子化的严格定义。
这里采用 Rieffel 在 *Non-commutative tori — a case study of non-commutative
differentiable manifolds* 中的 Fourier 构造，限于有限 Fourier 和的代数，
不涉及范数完备化。

取 Γ = ℤⁿ 时，mode k 对应于周期为 2π 的环面上的 exp(i k·x)。
给定常 Poisson 张量 Π，令 B(k,l) = -Π(k,l)，则两个模式的 Poisson 括号
是 B(k,l) 乘以 mode (k+l)。下述构造适用于任意交换频率群及反对称双加性 B。
任意有限 Fourier 和 H 都可作为 Hamiltonian。
-/
namespace OMA.S_mo_55909_c2
noncomputable section

abbrev Obs (Γ : Type) := Γ →₀ ℂ
variable {Γ : Type} [AddCommGroup Γ]

def mode (k : Γ) : Obs Γ := Finsupp.single k 1

abbrev ProductMap (Γ : Type) := Obs Γ →ₗ[ℂ] Module.End ℂ (Obs Γ)

/-- 以 w 为权的双线性 Fourier 卷积。 -/
def convolution (w : Γ → Γ → ℂ) : ProductMap Γ :=
  Finsupp.linearCombination ℂ fun k =>
    Finsupp.linearCombination ℂ fun l => w k l • mode (k + l)

def poisson (B : Γ →+ Γ →+ ℝ) : ProductMap Γ :=
  convolution fun k l => (B k l : ℂ)

/-- 代数意义下的 Weyl 量子化。算子作用于常函数 1 可恢复其符号。
算子复合对应于变形乘法。在 h = 0 处，交换子的导数逐系数等于
虚数单位乘以经典 Poisson 括号，即 Dirac 对应条件。 -/
structure Quantization (B : Γ →+ Γ →+ ℝ) where
  Q : ℝ → ProductMap Γ
  classical : Q 0 = convolution (fun _ _ => 1)
  unit : ∀ h, Q h (mode 0) = 1
  symbol : ∀ h f, Q h f (mode 0) = f
  composition : ∀ h f g, Q h (Q h f g) = Q h f * Q h g
  weyl : ∀ h k l, Q h (mode k) (mode l) =
    Complex.exp (h * Complex.I * (B k l : ℂ) / 2) • mode (k + l)
  dirac : ∀ H f k, HasDerivAt
    (fun h : ℝ => (Q h H f - Q h f H) k)
    (Complex.I * poisson B H f k) 0

theorem main : ∀ (Γ : Type) [AddCommGroup Γ] (B : Γ →+ Γ →+ ℝ),
    (∀ k l, B k l = -B l k) → Nonempty (Quantization B) := by sorry

end
end OMA.S_mo_55909_c2
