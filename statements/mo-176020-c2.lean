-- corrects: mo-176020
import Mathlib

/-!
MathOverflow 176020, Blow-up and tangent cone.
https://mathoverflow.net/questions/176020/blow-up-and-tangent-cone

采用经典复代数簇的闭点语言。E 取集合纤维的约化结构，像的切空间
由所有在像上消失的局部方程给出，因而也适用于像不闭的情形。
两个全称命题分别取否定，第二问只考察微分确实能射影化的收缩。
-/

namespace OMA.S_mo_176020_c2

noncomputable section

/-- 仿射开集的坐标环。 -/
structure Coord where
  R : Type
  [ring : CommRing R]
  [alg : Algebra ℂ R]
  domain : IsDomain R
  ft : Algebra.FiniteType ℂ R

instance (A : Coord) : CommRing A.R := A.ring
instance (A : Coord) : Algebra ℂ A.R := A.alg

abbrev Pt (A : Coord) := A.R →ₐ[ℂ] ℂ

/-- 仿射图以全部复点为定义域。 -/
structure Chart (S : Type) where
  A : Coord
  incl : Pt A → S
  inj : Function.Injective incl

variable {S T : Type}

/-- 在 x 的主开邻域 D(d) 上，映射落在目标图内，r 的拉回等于 a/d。 -/
def Pull (U : Chart S) (V : Chart T) (f : S → T)
    (x : Pt U.A) (r : V.A.R) (a d : U.A.R) : Prop :=
  x d ≠ 0 ∧ ∀ z : Pt U.A, z d ≠ 0 →
    ∃ w : Pt V.A, f (U.incl z) = V.incl w ∧ z a = z d * w r

def Regular (U : Chart S) (V : Chart T) (f : S → T) : Prop :=
  ∀ (x : Pt U.A) (y : Pt V.A), f (U.incl x) = V.incl y →
    ∀ r : V.A.R, ∃ a d, Pull U V f x r a d

/-- 对角线在每一对图的积中闭。积上的函数为有限个纯张量之和。 -/
def ClosedDiagonal (U V : Chart S) : Prop :=
  ∀ (x : Pt U.A) (y : Pt V.A), U.incl x ≠ V.incl y →
    ∃ (n : ℕ) (a : Fin n → U.A.R) (b : Fin n → V.A.R),
      (∑ i, x (a i) * y (b i)) ≠ 0 ∧
      ∀ (z : Pt U.A) (w : Pt V.A), U.incl z = V.incl w →
        (∑ i, z (a i) * w (b i)) = 0

/-- 有限仿射开覆盖。双向正则过渡保证交集开，各不可约图两两相交。 -/
structure Variety where
  carrier : Type
  charts : Set (Chart carrier)
  finite : charts.Finite
  inhabited : charts.Nonempty
  cover : ∀ s : carrier, ∃ U ∈ charts, ∃ x, U.incl x = s
  overlap : ∀ U ∈ charts, ∀ V ∈ charts, ∃ x y, U.incl x = V.incl y
  transition : ∀ U ∈ charts, ∀ V ∈ charts, Regular U V id
  separated : ∀ U ∈ charts, ∀ V ∈ charts, ClosedDiagonal U V

variable {M N : Variety}

def Morphism (M N : Variety) (f : M.carrier → N.carrier) : Prop :=
  ∀ U ∈ M.charts, ∀ V ∈ N.charts, Regular U V f

/-- 函数域判据。在一对相遇的图上，每个源坐标函数在非空开集上
均为目标函数之比的拉回。分母在像上不恒为零，无需支配整个目标。 -/
def BirationalOntoImage (M N : Variety) (f : M.carrier → N.carrier) : Prop :=
  ∃ U ∈ M.charts, ∃ V ∈ N.charts, ∃ (x : Pt U.A) (y : Pt V.A),
    f (U.incl x) = V.incl y ∧ ∀ r : U.A.R, ∃ a b : V.A.R,
      y b ≠ 0 ∧ ∀ (z : Pt U.A) (w : Pt V.A),
        f (U.incl z) = V.incl w → z r * w b = w a

def Vanishes (U : Chart S) (E : Set S) (a : U.A.R) : Prop :=
  ∀ z : Pt U.A, U.incl z ∈ E → z a = 0

/-- 非空闭纤维的不可约性。任意两个与之相交的基本开集在其上相交。 -/
def Irred (M : Variety) (E : Set M.carrier) : Prop :=
  E.Nonempty ∧ ∀ U ∈ M.charts, ∀ V ∈ M.charts, ∀ (a : U.A.R) (b : V.A.R),
    ¬ Vanishes U E a → ¬ Vanishes V E b →
    ∃ x y, U.incl x ∈ E ∧ U.incl x = V.incl y ∧ x a ≠ 0 ∧ y b ≠ 0

def Contracts (M N : Variety) (f : M.carrier → N.carrier)
    (E : Set M.carrier) (p : N.carrier) : Prop :=
  Morphism M N f ∧ BirationalOntoImage M N f ∧ Irred M E ∧
    ∀ s, s ∈ E ↔ f s = p

abbrev Functional (A : Coord) := A.R →ₗ[ℂ] ℂ

/-- 法空间 (I / mₓ I)ᵛ，其中 I 是 E 的消失理想。用延拓到整个坐标环的
线性泛函作代表，仅在 I 上取值。正则嵌入时这是通常的法丛纤维。 -/
def Normal (U : Chart S) (E : Set S) (x : Pt U.A) (v : Functional U.A) : Prop :=
  ∀ a b, Vanishes U E b → v (a * b) = x a * v b

/-- Zariski 切空间用取值在剩余域的导子表示。 -/
def Tangent (V : Chart T) (y : Pt V.A) (w : Functional V.A) : Prop :=
  ∀ a b, w (a * b) = y a * w b + y b * w a

/-- 射影化的无基点判据。拉回给出 mₚ/mₚ² ⊗ O_E → I/I²，
因此在 Proj_E Sym(I/I²) 上由一次齐次正则截面定义到 ℙTₚY 的映射。
它处处为态射恰当且仅当每个非零法向量上至少一个截面非零。
当 r(p)=0 且 f* r=a/d 时，a 在 E 上消失，截面在 v 上取值 v(a)/d(x)。 -/
def Projectivizes (M N : Variety) (f : M.carrier → N.carrier)
    (E : Set M.carrier) (p : N.carrier) : Prop :=
  ∀ U ∈ M.charts, ∀ V ∈ N.charts, ∀ (x : Pt U.A) (y : Pt V.A),
    U.incl x ∈ E → V.incl y = p → ∀ v : Functional U.A, Normal U E x v →
    (∃ b, Vanishes U E b ∧ v b ≠ 0) →
    ∃ r a d, y r = 0 ∧ Pull U V f x r a d ∧ v a ≠ 0

/-- 射影像的仿射锥，含零向量。逐图写出微分的图像方程。 -/
def Cone (M : Variety) (V : Chart T) (f : M.carrier → T)
    (E : Set M.carrier) (y : Pt V.A) : Set (Functional V.A) :=
  {w | Tangent V y w ∧ ∃ U ∈ M.charts, ∃ x : Pt U.A, U.incl x ∈ E ∧
    ∃ v : Functional U.A, Normal U E x v ∧
      ∀ r a d, y r = 0 → Pull U V f x r a d → x d * w r = v a}

def Spans (M N : Variety) (f : M.carrier → N.carrier)
    (E : Set M.carrier) (p : N.carrier) : Prop :=
  ∀ V ∈ N.charts, ∀ y : Pt V.A, V.incl y = p → ∀ w : Functional V.A,
    (Tangent V y w ∧ ∀ r, Vanishes V (Set.range f) r → w r = 0) ↔
      w ∈ Submodule.span ℂ (Cone M V f E y)

theorem main :
    (¬ ∀ (M N : Variety) (f : M.carrier → N.carrier) (E : Set M.carrier) (p : N.carrier),
      Contracts M N f E p → Projectivizes M N f E p) ∧
    (¬ ∀ (M N : Variety) (f : M.carrier → N.carrier) (E : Set M.carrier) (p : N.carrier),
      Contracts M N f E p → Projectivizes M N f E p → Spans M N f E p) := by sorry

end
end OMA.S_mo_176020_c2
