-- corrects: mo-239063
import Mathlib

/-!
MathOverflow 239063, https://mathoverflow.net/questions/239063
取 Brown–Gordon, Poisson orders, symplectic reflection algebras and representation
theory, §3.6, Remark (1) 的线性 Poisson 族（交换 x, y 并反转括号符号）。
这是三维可解 Lie 代数的 Lie–Poisson 括号，因而由其泛包络代数的 PBW 过滤产生。

正特征下不预设存在解析叶。这里直接问能否通过给定点找到光滑、连通、
局部闭且切空间处处等于 Hamilton 分布的极大代数子簇。
先对任意三变量多项式 Poisson 括号给出由素 Poisson 超曲面构造叶的充分条件。
再对上述线性族在 xy ≠ 0 上给出充要判据。肯定时构造的叶是 y = c xⁿ, x ≠ 0 的图像，
投影到 (x,z) 即同构于 Gₘ × A¹，并证明对所有不可约积分集的极大性。
否定时排除任何满足切空间等式的点集。这个障碍与原帖补充中退化为单点的
辛核不同，也不把不存在代数积分叶解释为存在解析叶。
-/

namespace OMA.S_mo_239063_c2

open MvPolynomial

abbrev Poly (K : Type) [Field K] := MvPolynomial (Fin 3) K
abbrev Point (K : Type) := Fin 3 → K
abbrev VF (K : Type) [Field K] := Derivation K (Poly K) (Poly K)

variable {K : Type} [Field K]

noncomputable def weight (a : K) : VF K :=
  (X 0 : Poly K) • pderiv (0 : Fin 3) + (C a * X 1 : Poly K) • pderiv (1 : Fin 3)

/-- {z,x} = x, {z,y} = a y, {x,y} = 0。每个 Hamilton 算子本身是 K 导子。 -/
noncomputable def ham (a : K) (f : Poly K) : VF K :=
  pderiv (2 : Fin 3) f • weight a - weight a f • pderiv (2 : Fin 3)

def PoissonLaws (H : Poly K → VF K) : Prop :=
  (∀ f, H f f = 0) ∧
  (∀ f g, H f g = -H g f) ∧
  ∀ f g h, H f (H g h) + H g (H h f) + H h (H f g) = 0

def Vanishes (S : Set (Point K)) (f : Poly K) : Prop :=
  ∀ q ∈ S, eval q f = 0

/-- 用消失理想计算 Zariski 切空间。仿射空间的任意切向量都可用常系数
多项式向量场表示，在一点比较向量只需比较三个坐标函数上的作用。 -/
def IntegralSet (H : Poly K → VF K) (S : Set (Point K)) : Prop :=
  ∀ q ∈ S, ∀ V : VF K,
    (∀ f, Vanishes S f → eval q (V f) = 0) ↔
      ∃ g : Poly K, ∀ i : Fin 3, eval q (V (X i)) = eval q (H g (X i))

/-- 非空集的消失理想为素理想即 Zariski 不可约。 -/
def Irred (S : Set (Point K)) : Prop :=
  S.Nonempty ∧ ∀ f g, Vanishes S (f * g) → Vanishes S f ∨ Vanishes S g

def MaximalIntegral (H : Poly K → VF K) (S : Set (Point K)) : Prop :=
  Irred S ∧ IntegralSet H S ∧
  ∀ T, S ⊆ T → Irred T → IntegralSet H T → T = S

/-- 素 Poisson 超曲面上选取 {z,x} 非零的主开集。 -/
def patch (H : Poly K → VF K) (F : Poly K) : Set (Point K) :=
  {q | eval q F = 0 ∧ eval q (H (X 2) (X 0)) ≠ 0}

/-- 在开集上用偏导数检验光滑性，并要求补集上的 Poisson 张量为零。
这样可保证叶不能延拓到边界。 -/
def HypersurfaceCriterion (K : Type) [Field K] : Prop :=
  ∀ (H : Poly K → VF K) (F : Poly K), PoissonLaws H → Prime F →
    (∀ g, F ∣ H g F) → (patch H F).Nonempty →
    (∀ q ∈ patch H F, eval q (pderiv (1 : Fin 3) F) ≠ 0) →
    (∀ q : Point K, eval q F = 0 → eval q (H (X 2) (X 0)) = 0 →
      ∀ g (i : Fin 3), eval q (H g (X i)) = 0) →
    MaximalIntegral H (patch H F)

def surface (n : ℕ) (c : K) : Set (Point K) :=
  {q | q 0 ≠ 0 ∧ q 1 = c * q 0 ^ n}

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p],
    HypersurfaceCriterion K ∧
    (∀ a : K, PoissonLaws (ham a)) ∧
    (∀ (a : K) (q : Point K), q 0 ≠ 0 → q 1 ≠ 0 →
      ((∃ S, q ∈ S ∧ IntegralSet (ham a) S) ↔ a ^ p = a) ∧
      (a ^ p = a → ∃ (n : ℕ) (c : K), (n : K) = a ∧ q ∈ surface n c ∧
        MaximalIntegral (ham a) (surface n c))) ∧
    (∃ a : K, ∀ q : Point K, q 0 ≠ 0 → q 1 ≠ 0 →
      ¬ ∃ S, q ∈ S ∧ IntegralSet (ham a) S) := by sorry

end OMA.S_mo_239063_c2
