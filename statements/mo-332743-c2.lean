-- corrects: mo-332743
import Mathlib

/-!
在连续函数环的模范畴中寻找一个对子模和商模封闭的满子范畴。
这些封闭条件保证子对象就是通常的子模，故可用 Module.Finite 表示有限生成。
用态射的可分离性表述生成性。最后一项要求存在一对不同的态射，
任何有限生成投射对象出发的态射都无法分辨它们，因而任意这类对象的余积也不能生成。
-/

open CategoryTheory

namespace OMA.S_mo_332743_c2

abbrev R := C(ℝ, ℝ)

def generates (P : ObjectProperty (ModuleCat.{0} R))
    (Q : P.FullSubcategory → Prop) : Prop :=
  ∀ ⦃X Y : P.FullSubcategory⦄ (f g : X ⟶ Y),
    (∀ (A : P.FullSubcategory), Q A → ∀ h : A ⟶ X, h ≫ f = h ≫ g) → f = g

theorem main :
    ∃ P : ObjectProperty (ModuleCat.{0} R),
      P.IsClosedUnderSubobjects ∧ P.IsClosedUnderQuotients ∧
      ∃ _ : Abelian P.FullSubcategory,
        IsGrothendieckAbelian.{0} P.FullSubcategory ∧
        EnoughProjectives P.FullSubcategory ∧
        generates P (fun A => Module.Finite R A.obj) ∧
        ¬ generates P (fun A => Module.Finite R A.obj ∧ Projective A) := by sorry

end OMA.S_mo_332743_c2
