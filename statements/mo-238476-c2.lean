-- corrects: mo-238476
import Mathlib

namespace OMA.S_mo_238476_c2

open MvPolynomial

/-!
MathOverflow 238476，https://mathoverflow.net/questions/238476

问题的前提是原像在每一点附近能由一个方程定义。这里问这个前提是否成立，
并保留题中原像真包含于关联簇的条件。采用代数闭域上的几何点，甚至只要求
零集相同。若此命题不成立，概形意义下也不可能总有一个局部定义方程。
-/

abbrev Point (K ι : Type) [Field K] := Projectivization K (ι → K)
abbrev Triple (K ι : Type) [Field K] := Point K ι × Point K ι × Point K ι

variable {K ι : Type} [Field K]

/-- 射影点集的仿射锥，包括锥顶。 -/
def cone (A : Set (Point K ι)) : Set (ι → K) :=
  {x | x = 0 ∨ ∃ hx : x ≠ 0, Projectivization.mk K x hx ∈ A}

/-- 在仿射锥的非零点使用 Jacobian 判据。在基本开集 D(g) 中由一组方程
局部切出，并且所选列组成非奇异对角子矩阵。任意满行秩的 Jacobian
在该点都可经常数可逆行变换化为这种形式。 -/
def SmoothAtConePoint (A : Set (Point K ι)) (x : ι → K) : Prop :=
  ∃ (g : MvPolynomial ι K) (J : Set ι) (F : ι → MvPolynomial ι K),
    aeval x g ≠ 0 ∧
    (∀ y, aeval y g ≠ 0 → (y ∈ cone A ↔ ∀ i ∈ J, aeval y (F i) = 0)) ∧
    (∀ i ∈ J, aeval x (pderiv i (F i)) ≠ 0) ∧
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → aeval x (pderiv j (F i)) = 0)

/-- 非空射影闭集，锥的消失理想为素理想，且锥去掉锥顶后光滑。 -/
def SmoothProjectiveVariety (A : Set (Point K ι)) : Prop :=
  A.Nonempty ∧
  (∃ E : Set (MvPolynomial ι K), ∀ x, x ∈ cone A ↔ ∀ f ∈ E, aeval x f = 0) ∧
  (vanishingIdeal K (cone A)).IsPrime ∧
  ∀ x ∈ cone A, x ≠ 0 → SmoothAtConePoint A x

/-- 三个射影点的三组齐次坐标。 -/
def blocks {R : Type} (x y z : ι → R) (i : Fin 3 × ι) : R :=
  ![x, y, z] i.1 i.2

def Represents (p : Triple K ι) (w : Fin 3 × ι → K) : Prop :=
  ∃ (x y z : ι → K) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0),
    p = (Projectivization.mk K x hx, Projectivization.mk K y hy,
      Projectivization.mk K z hz) ∧ w = blocks x y z

/-- 每一组坐标分别齐次的多项式。 -/
def MultiHomogeneous (f : MvPolynomial (Fin 3 × ι) K) : Prop :=
  ∃ d : Fin 3 → ℕ, ∀ (c : Fin 3 → K) (w : Fin 3 × ι → K),
    aeval (fun i : Fin 3 × ι => c i.1 * w i) f =
      (∏ j, c j ^ d j) * aeval w f

def VanishesAt (f : MvPolynomial (Fin 3 × ι) K) (p : Triple K ι) : Prop :=
  ∀ w, Represents p w → aeval w f = 0

/-- 两端点不同，第三点所代表的一维子空间包含在两端点的线性张成中。 -/
def secantTriples (A : Set (Point K ι)) : Set (Triple K ι) :=
  {p | p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.1 ≠ p.2.1 ∧
    p.2.2.submodule ≤ p.1.submodule ⊔ p.2.1.submodule}

/-- S_X 是割线三元组在射影空间乘积中的 Zariski 闭包，
即所有在这些三元组上消失的多齐次方程的公共零点集。 -/
def incidence (A : Set (Point K ι)) : Set (Triple K ι) :=
  {p | p.1 ∈ A ∧ p.2.1 ∈ A ∧
    ∀ f, MultiHomogeneous f → (∀ q ∈ secantTriples A, VanishesAt f q) → VanishesAt f p}

def φ (p : Triple K ι) : Point K ι := p.2.2

def inverseImage (A : Set (Point K ι)) : Set (Triple K ι) :=
  incidence A ∩ φ ⁻¹' A

/-- 在包含 p 的基本开集 D(g) 上，由 f 的零集切出原像。
可在标准仿射图中将局部正则函数清分母，再对三组坐标分别齐次化。
多齐次性保证对每组非零代表元作检验等价于在射影点上作检验。 -/
def HasLocalEquation (A : Set (Point K ι)) (p : Triple K ι) : Prop :=
  ∃ g f : MvPolynomial (Fin 3 × ι) K, MultiHomogeneous g ∧ MultiHomogeneous f ∧
    (∀ w, Represents p w → aeval w g ≠ 0) ∧
    ∀ q ∈ incidence A, ∀ w, Represents q w → aeval w g ≠ 0 →
      (aeval w f = 0 ↔ q ∈ inverseImage A)

theorem main :
    ∀ (K ι : Type) [Field K] [IsAlgClosed K] [Finite ι] (A : Set (Point K ι)),
      SmoothProjectiveVariety A → A ≠ Set.univ → inverseImage A ≠ incidence A →
      ∀ p ∈ inverseImage A, HasLocalEquation A p := by sorry

end OMA.S_mo_238476_c2
