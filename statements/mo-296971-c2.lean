-- corrects: mo-296971
import Mathlib

/-!
https://mathoverflow.net/questions/296971
Bismut–Lebeau《Complex immersions and Quillen metrics》命题 8.9。
在任意一点取管状坐标 F(y,z) = exp_y(z)，原点的前 m 个坐标和后 n 个坐标分别
为切空间和法空间的标准正交基。沿 Y 的法标架在原点法向平行，再沿法测地线
平行延拓整个正交标架。B 是 dF 在此标架下的矩阵（正交余标架），ω 是拉回的
Levi-Civita 联络形式。以下用局部标架的结构方程表述。闭嵌入只用于取得管状邻域，
计算完全在一个坐标片内进行。B 在原点为恒等，故在附近可逆。
原点处底和纤维的参考密度均为 1，沿该纤维的体积比为 |det B|。

变分 F(sX,t(Z+sW)) 同时包含移动基点和改变初速。radial 表示速度在平行
标架中等于初速且标架沿径向平行。结论包括该变分场的初值、Jacobi 方程和
体积比的一阶导数。曲率项按 J″ = R(γ′, J)γ′ 的顺序书写。m 为实维数，论文中 m = 2 dim_ℂ Y。
-/
namespace OMA.S_mo_296971_c2
open Filter Topology
noncomputable section

abbrev Idx (m n : ℕ) := Fin m ⊕ Fin n
abbrev V (m n : ℕ) := Idx m n → ℝ
abbrev Op (m n : ℕ) := V m n →L[ℝ] V m n
variable {m n : ℕ}

def tan (u : V m n) : Prop := ∀ j, u (.inr j) = 0
def nor (u : V m n) : Prop := ∀ i, u (.inl i) = 0
def e (i : Idx m n) : V m n := Pi.single i 1
def projN (u : V m n) : V m n := Sum.elim (fun _ => 0) (fun j => u (.inr j))

structure Tube (m n : ℕ) where
  B : V m n → Op m n
  ω : V m n → V m n →L[ℝ] Op m n
  smoothB : ContDiffAt ℝ 2 B 0
  smoothω : ContDiffAt ℝ 1 ω 0
  adapted : B 0 = ContinuousLinearMap.id ℝ _
  metric : ∀ᶠ p in 𝓝 (0 : V m n), ∀ u v w : V m n,
    (ω p u v) ⬝ᵥ w + v ⬝ᵥ (ω p u w) = 0
  torsion : ∀ᶠ p in 𝓝 (0 : V m n), ∀ u v : V m n,
    fderiv ℝ B p u v + ω p u (B p v) = fderiv ℝ B p v u + ω p v (B p u)
  base : ∀ᶠ p in 𝓝 (0 : V m n), tan p → ∀ u, tan u → tan (B p u)
  parallelN : ∀ X Z, tan X → nor Z → tan (ω 0 X Z)
  radial : ∀ᶠ p in 𝓝 (0 : V m n), ∀ z, nor z → ∀ t : ℝ, tan (p - t • z) →
    B p z = z ∧ ω p z = 0

variable (D : Tube m n)

def path (X W Z : V m n) (s t : ℝ) := s • X + t • (Z + s • W)

def jacobi (X W Z : V m n) (t : ℝ) := D.B (t • Z) (X + t • W)

/-- 拉回曲率 R(dF u, dF v)，在平行标架中作用于 w。 -/
def curvature (p u v w : V m n) :=
  fderiv ℝ D.ω p u v w - fderiv ℝ D.ω p v u w +
    D.ω p u (D.ω p v w) - D.ω p v (D.ω p u w)

def density (z : V m n) : ℝ :=
  |(Matrix.of fun i j : Idx m n => D.B z (e j) i).det|

/-- 第二基本形式 A(X)Y 是环境协变导数的法向分量。 -/
def II (X Y : V m n) :=
  projN (fderiv ℝ D.B 0 X Y + D.ω 0 X (D.B 0 Y))

def mean : V m n :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, II D (e (.inl i)) (e (.inl i))

theorem main : ∀ (m n : ℕ) (_ : 0 < m) (D : Tube m n) (Z : V m n), nor Z →
    (∀ X W : V m n, tan X → nor W →
      (∀ t : ℝ, jacobi D X W Z t =
        D.B (path X W Z 0 t) (deriv (fun s => path X W Z s t) 0)) ∧
      tan (D.ω 0 X Z) ∧
      jacobi D X W Z 0 = X ∧
      HasDerivAt (jacobi D X W Z) (W + D.ω 0 X Z) 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (deriv (jacobi D X W Z))
        (curvature D (t • Z) Z (X + t • W) Z) t) ∧
    HasDerivAt (fun t : ℝ => density D (t • Z))
      (∑ i : Fin m, D.ω 0 (e (.inl i)) Z (.inl i)) 0 ∧
    DifferentiableAt ℝ (density D) 0 ∧
    fderiv ℝ (density D) 0 Z = -(m : ℝ) * (mean D ⬝ᵥ Z) := by sorry

end
end OMA.S_mo_296971_c2
