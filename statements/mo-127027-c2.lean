-- corrects: mo-127027
import Mathlib

/-!
# K-equivalence 与公共模型的选择无关
https://mathoverflow.net/questions/127027

采用公共解消的通常约定，要求见证态射 q 固有，避免限制到开集时丢失除子。
四个簇的函数域均标记为同一个 k 上的域 K。态射保持标记，因而两组态射
诱导相同的 X 到 Y 的双有理映射。

把典范束看成有理最高次微分形式空间中的可逆层。两拉回同构当且仅当
存在同一个非零有理函数，乘以它在每个茎上都把前者变为后者。
这样允许线性等价，无须选取相等的典范除子。
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OMA.S_mo_127027_c2
noncomputable section

variable (k K : Type) [Field k] [Field K] [Algebra k K]

/-- 光滑、分离、整的有限型 k 概形，带有函数域标记。 -/
structure Model where
  space : Scheme.{0}
  [integral : IsIntegral space]
  base : space ⟶ Spec (.of k)
  [finiteType : LocallyOfFiniteType base]
  [qc : QuasiCompact base]
  [smooth : Smooth base]
  [separated : IsSeparated base]
  mark : space.functionField ≅ CommRingCat.of K
  base_eq : Spec.map mark.hom ≫
    space.fromSpecStalk (genericPoint space) ≫ base =
    Spec.map (CommRingCat.ofHom (algebraMap k K))

variable {k K}

def Model.eta (X : Model k K) : Spec (.of K) ⟶ X.space :=
  letI := X.integral
  Spec.map X.mark.hom ≫
    X.space.fromSpecStalk (genericPoint X.space)

def Model.toField (X : Model k K) (x : X.space) : X.space.presheaf.stalk x ⟶ .of K :=
  letI := X.integral
  X.space.presheaf.stalkSpecializes ((genericPoint_spec X.space).specializes trivial) ≫ X.mark.hom

/-- 把局部环嵌入共同的函数域。 -/
def Model.atPoint (X : Model k K) (x : X.space) : LocalSubring K :=
  LocalSubring.range (X.toField x).hom

/-- 在标记后的函数域上诱导恒等映射的双有理 k 态射。 -/
structure Arrow (T X : Model k K) where
  map : T.space ⟶ X.space
  base_eq : map ≫ X.base = T.base
  generic : T.eta ≫ map = X.eta

variable (k K)

/-- 光滑簇在一般点处的相对维数。 -/
abbrev dimK := Module.finrank K Ω[K⁄k]

/-- 有理最高次微分形式。 -/
abbrev TopForm := ⋀[K]^(dimK k K) Ω[K⁄k]

variable {k K}

/-- 典范束在 x 处的茎由局部函数的微分的最高次外积生成。 -/
def canonicalStalk (X : Model k K) (x : X.space) :
    Submodule (X.atPoint x).toSubring (TopForm k K) :=
  Submodule.span (X.atPoint x).toSubring
    (Set.range fun a : Fin (dimK k K) → (X.atPoint x).toSubring =>
      exteriorPower.ιMulti K (dimK k K) (fun i => KaehlerDifferential.D k K (a i : K)))

def IsFrame (X : Model k K) (x : X.space) (a : TopForm k K) : Prop :=
  a ≠ 0 ∧ canonicalStalk X x = Submodule.span (X.atPoint x).toSubring {a}

/-- 拉回后，原来的局部基仍为源点局部环 R 上的基。要求两边都有基，
且对任意一对基，乘以 c 的矩阵系数 r 是 R 中的单位。 -/
def Identifies (c : Kˣ) {X Y : Model k K} (x : X.space) (y : Y.space) (R : Subring K) : Prop :=
  (∃ a, IsFrame X x a) ∧ (∃ b, IsFrame Y y b) ∧
  ∀ a b, IsFrame X x a → IsFrame Y y b →
    ∃ r : Kˣ, (c : K) • a = (r : K) • b ∧ (r : K) ∈ R ∧ ((r⁻¹ : Kˣ) : K) ∈ R

/-- 用一个全局有理乘子逐茎检验 f*ω_X ≅ g*ω_Y。 -/
def PullbacksIso {T X Y : Model k K} (f : Arrow T X) (g : Arrow T Y) : Prop :=
  ∃ c : Kˣ, ∀ u : T.space,
    Identifies (X := X) (Y := Y) c (f.map u) (g.map u) (T.atPoint u).toSubring

/-- 在同一双有理映射的任意另一光滑模型 W 上，两典范束的拉回仍同构。
显式写出光滑簇 W 的正规性。本方向只需要 q 固有。 -/
theorem main : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (X Y : Model k K),
    (∃ (Z : Model k K) (q : Arrow Z X) (p : Arrow Z Y),
      IsProper q.map ∧ PullbacksIso q p) →
    ∀ (W : Model k K), (∀ w : W.space, IsIntegrallyClosedIn (W.atPoint w).toSubring K) →
    ∀ (t : Arrow W X) (s : Arrow W Y), PullbacksIso t s := by sorry

end
end OMA.S_mo_127027_c2
