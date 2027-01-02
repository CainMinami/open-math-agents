-- corrects: mo-477616
import Mathlib

/-!
# 有限支配态射的 ℚₗ 层与迹分裂

https://mathoverflow.net/questions/477616 ，Sawin 的命题 1.3。

采用 Bhatt–Scholze 的 pro-étale 模型。系数环层在 U 上取连续函数
C(|U|, ℚₗ)。对有限态射，Rf! ℚₗ = Rf* ℚₗ 由零次的直接像层表示，
在 U 上取 C(|U ×_Y X|, ℚₗ)。伴随单位由沿第一投影拉回函数给出。
SGA 4 XVII 6.2.4–5 的迹涉及纤维权重。第一部分从相容的非负整数重数
构造迹。第二部分独立处理原题给定的迹，仅用其作用于全局常数 1
在泛点的值，推出导出范畴中的复合公式和分裂。分裂不要求另给权重。

可构造导出范畴是全三角子范畴。在环境导出范畴中证明以单位
为首箭头的每个正合三角都分裂，因而补项可以取该子范畴中的锥。
-/

namespace OMA.S_mo_477616_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

noncomputable section

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev Coeff := ULift.{1} ℚ_[ℓ]

def continuousRings : Scheme.{0}ᵒᵖ ⥤ RingCat.{1} where
  obj U := RingCat.of C(U.unop, Coeff ℓ)
  map g := RingCat.ofHom
    (ContinuousMap.compRightAlgHom (Coeff ℓ) (Coeff ℓ) g.unop.base.hom).toRingHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def coefficients : Sheaf proetaleTopology.{0} RingCat.{1} :=
  ⟨continuousRings ℓ, by
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat.{1})]
    exact Presheaf.IsSheaf.of_le proetaleTopology_le_fpqcTopology
      (isSheaf_fpqcTopology_continuousMapPresheaf (Coeff ℓ))⟩

variable (Y : Scheme.{0})

def rings : Sheaf (ProEt.topology Y) RingCat.{1} :=
  ((ProEt.forget Y).sheafPushforwardContinuous _ _ (proetaleTopology.over Y)).obj
    ((coefficients ℓ).over Y)

abbrev Modules := SheafOfModules.{1} (rings ℓ Y)

def constantQ : Modules ℓ Y := SheafOfModules.unit (rings ℓ Y)

variable {Y} {X : Scheme.{0}} (f : X ⟶ Y)

def directImage : Modules ℓ Y :=
  (SheafOfModules.pushforward (𝟙 (rings ℓ Y)) (F := ProEt.forget Y)
    (R := (coefficients ℓ).over Y)).obj
      ((SheafOfModules.overPullback (coefficients ℓ) f).obj
        (SheafOfModules.unit ((coefficients ℓ).over X)))

def adjUnit : constantQ ℓ Y ⟶ directImage ℓ f :=
  (SheafOfModules.pushforward (𝟙 (rings ℓ Y)) (F := ProEt.forget Y)
    (R := (coefficients ℓ).over Y)).map
      (SheafOfModules.unitToPushforwardObjUnit
        ((coefficients ℓ).toPushforwardOverPullback f))

def degree [IsIntegral X] : ℕ := f.residueDegree (genericPoint X)

/-- 沿 U ⟶ V 作基变换所诱导的 U ×_Y X ⟶ V ×_Y X。 -/
def onPullback {U V : Y.ProEt} (g : U ⟶ V) : pullback U.hom f ⟶ pullback V.hom f :=
  ((Over.pullback f).map ((ProEt.forget Y).map g)).left

/-- 每个纤维按重数列出 deg f 个点，枚举次序没有意义。最后一条是开闭集
上重数局部常值的无序表述。对有限个开闭集取公共布尔分割后，每块内
点数局部不变就允许在邻域内重新排列各点，使其落入指定的开闭集。 -/
structure FibreWeights [IsIntegral X] where
  point : ∀ U : Y.ProEt, U.left → Fin (degree f) → ↥(pullback U.hom f)
  liesOver : ∀ (U : Y.ProEt) (y : U.left) i, pullback.fst U.hom f (point U y i) = y
  baseChange : ∀ {U V : Y.ProEt} (g : U ⟶ V) (y : U.left),
    ∃ σ : Equiv.Perm (Fin (degree f)), ∀ i,
      onPullback f g (point U y i) = point V (((ProEt.forget Y).map g).left y) (σ i)
  clopens : ∀ (U : Y.ProEt) (S : Fin (degree f) → Set ↥(pullback U.hom f)), (∀ i, IsClopen (S i)) →
    IsOpen {y | ∃ σ : Equiv.Perm (Fin (degree f)), ∀ i, point U y (σ i) ∈ S i}

/-- 迹在每个 pro-étale 测试对象上的逐点公式。 -/
def IsFibreTrace [IsIntegral X] (w : FibreWeights f)
    (tr : directImage ℓ f ⟶ constantQ ℓ Y) : Prop :=
  ∀ (U : Y.ProEt) (s : C(↥(pullback U.hom f), Coeff ℓ)) (y : U.left),
    (show C(U.left, Coeff ℓ) from tr.val.app (op U) s) y =
      ∑ i, s (w.point U y i)

def traceAtGeneric [IsIntegral Y] (tr : directImage ℓ f ⟶ constantQ ℓ Y) : ℚ_[ℓ] :=
  let U := op (ProEt.mk (𝟙 Y))
  let s : C(Y, Coeff ℓ) := tr.val.app U (1 : C(↥(pullback (𝟙 Y) f), Coeff ℓ))
  (s (genericPoint Y)).down

/-- 单位是第一项嵌入，迹除以次数是同一直和分解的第一投影。 -/
def Decomposes {C : Type 2} [Category.{2} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {A B : C} (i : A ⟶ B) (t : B ⟶ A) (d : ℕ) : Prop :=
  i ≫ t = d • 𝟙 A ∧
  ∃ r : B ⟶ A, i ≫ r = 𝟙 A ∧ d • r = t ∧
  ∀ (K : C) (q : B ⟶ K) (δ : K ⟶ A⟦(1 : ℤ)⟧),
    Triangle.mk i q δ ∈ distTriang C →
      δ = 0 ∧ ∃ e : B ≅ A ⊞ K, i ≫ e.hom = biprod.inl ∧
        e.hom ≫ biprod.fst = r ∧ e.hom ≫ biprod.snd = q

theorem main :
    ∀ (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime], ℓ ≠ p →
    ∀ {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
      (a : X ⟶ Spec (CommRingCat.of (ZMod p))) (b : Y ⟶ Spec (CommRingCat.of (ZMod p)))
      [GeometricallyIntegral a] [GeometricallyIntegral b] [IsSeparated a] [IsSeparated b]
      [LocallyOfFiniteType a] [QuasiCompact a] [LocallyOfFiniteType b] [QuasiCompact b]
      (f : X ⟶ Y) [IsFinite f] [IsDominant f], f ≫ b = a →
    (∀ w : FibreWeights f, ∃ tr : directImage ℓ f ⟶ constantQ ℓ Y,
      IsFibreTrace ℓ f w tr ∧ traceAtGeneric ℓ f tr = (degree f : ℚ_[ℓ])) ∧
    (∀ tr : directImage ℓ f ⟶ constantQ ℓ Y,
      traceAtGeneric ℓ f tr = (degree f : ℚ_[ℓ]) →
        letI := HasDerivedCategory.standard (Modules ℓ Y)
        let D := DerivedCategory.singleFunctor (Modules ℓ Y) 0
        Decomposes (D.map (adjUnit ℓ f)) (D.map tr) (degree f)) := by
  sorry

end

end OMA.S_mo_477616_c2
