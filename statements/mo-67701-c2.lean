-- corrects: mo-67701
import Mathlib

/-!
在复赋范空间富集的内积空间范畴上，考虑反变富集函子 F。
若标量上的取值由一个生成元自由生成，且所有标量探针能分离元素，
则在完备对象 H 上，从可表函子到 F 的每个富集自然变换
都唯一来自一个内积向量。取 F 为标量对象所表示的函子即得 Riesz。
-/
namespace OMA.S_mo_67701_c2
noncomputable section
open ContinuousLinearMap

structure Space where
  V : Type
  [group : NormedAddCommGroup V]
  [ip : InnerProductSpace ℂ V]
instance (X : Space) : NormedAddCommGroup X.V := X.group
instance (X : Space) : InnerProductSpace ℂ X.V := X.ip

abbrev Hom (X Y : Space) := X.V →L[ℂ] Y.V
abbrev C : Space := ⟨ℂ⟩
def point (X : Space) (x : X.V) : Hom C X :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight x

structure Presheaf where
  val : Space → Type
  [group : ∀ X, NormedAddCommGroup (val X)]
  [normed : ∀ X, NormedSpace ℂ (val X)]
  pull : ∀ {X Y}, Hom X Y →L[ℂ] val Y →L[ℂ] val X
  unit : ∀ (X) (a : val X), pull (X := X) (Y := X) (ContinuousLinearMap.id ℂ X.V) a = a
  law : ∀ {X Y Z} (f : Hom X Y) (g : Hom Y Z) (a : val Z),
    pull (X := X) (Y := Z) (g.comp f) a = pull f (pull g a)
instance (F : Presheaf) (X : Space) : NormedAddCommGroup (F.val X) := F.group X
instance (F : Presheaf) (X : Space) : NormedSpace ℂ (F.val X) := F.normed X

abbrev Y (H : Space) : Presheaf where
  val X := Hom X H
  pull := fun {X Z} => (compL ℂ X.V Z.V H.V).flip
  unit _ _ := rfl
  law _ _ _ := rfl

structure NatFrom (H : Space) (F : Presheaf) where
  app : ∀ X, Hom X H →L[ℂ] F.val X
  natural : ∀ {X Z} (f : Hom X Z) (g : Hom Z H),
    app X (g.comp f) = F.pull f (app Z g)

def pairing (H : Space) (F : Presheaf) (e : F.val C) (x : H.V) : F.val H :=
  F.pull (X := H) (Y := C) (innerSL ℂ x) e

def Detected (F : Presheaf) : Prop :=
  ∀ (H : Space) (a b : F.val H), (∀ x, F.pull (point H x) a = F.pull (point H x) b) → a = b

theorem main :
    ∃ yon : ∀ (H : Space) (F : Presheaf), F.val H ≃ NatFrom H F,
      (∀ H F a X (f : Hom X H), (yon H F a).app X f = F.pull f a) ∧
      (∀ (F : Presheaf) (e : F.val C), Detected F →
        Function.Bijective (fun z : ℂ => z • e) →
        ∀ H : Space, Function.Injective (pairing H F e) ∧
          (CompleteSpace H.V → ∀ α : NatFrom H F, ∃! x, yon H F (pairing H F e x) = α)) ∧
      (∀ H : Space, CompleteSpace H.V →
        ∃ R : H.V ≃ₗᵢ⋆[ℂ] StrongDual ℂ H.V,
          (∀ x y, R x y = inner ℂ x y) ∧
          ∀ x X (f : Hom X H) (v : X.V),
            (yon H (Y C) (R x)).app X f v = inner ℂ x (f v)) := by sorry
end
end OMA.S_mo_67701_c2
