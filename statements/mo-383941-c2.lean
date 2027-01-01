-- corrects: mo-383941
import Mathlib

/-!
# A bicategorical representation theorem

MathOverflow 383941，https://mathoverflow.net/questions/383941

原题要求同一个终性概念满足 lax slice 条件和表示判据。这里将终性理解为
双范畴中对象的内在性质。同一个双范畴可以用不同坐标描述，终性谓词只能
使用总双范畴和指定对象，不能依赖投影、笛卡尔箭头的选取等额外数据。
-/

namespace OMA.S_mo_383941_c2

open CategoryTheory Bicategory Opposite
open Bicategory.Opposite
open scoped Pseudofunctor.StrongTrans

/-- A representation by a pseudonatural transformation with equivalences
as components. -/
def Representable {B : Type} [Bicategory.{0, 0} B] (F : Bᵒᵖ ⥤ᵖ Cat.{0, 0}) : Prop :=
  ∃ (X : B) (η : Pseudofunctor.StrongTrans (Bicategory.yoneda.obj X) F),
    ∀ A : Bᵒᵖ, (η.app A).toFunctor.IsEquivalence

/-- Coordinates identifying E with the lax bicategory of elements of F.
Objects and arrows are exactly the indicated pairs. A 2-cell is exactly
a base 2-cell making the fibre triangle commute. The projection is strict
(as in the Grothendieck construction), so it also determines whiskering,
vertical composition, unitors and associators by uniqueness of 2-cell lifts.
Neither bicategory nor F is required to be strict. -/
structure Elements {B : Type} [Bicategory.{0, 0} B] (F : Bᵒᵖ ⥤ᵖ Cat.{0, 0})
    (E : Type) [Bicategory.{0, 0} E] where
  p : StrictPseudofunctor E B
  elt (a : E) : F.obj (op (p.obj a))
  objects : Function.Bijective (fun a => (⟨p.obj a, elt a⟩ : Σ b : B, F.obj (op b)))
  fibre {a b : E} (f : a ⟶ b) : elt a ⟶ (F.map (p.map f).op).toFunctor.obj (elt b)
  arrows (a b : E) : Function.Bijective (fun f : a ⟶ b =>
    (⟨p.map f, fibre f⟩ : Σ u : p.obj a ⟶ p.obj b, elt a ⟶ (F.map u.op).toFunctor.obj (elt b)))
  identity (a : E) :
    (⟨p.map (𝟙 a), fibre (𝟙 a)⟩ :
      Σ u : p.obj a ⟶ p.obj a, elt a ⟶ (F.map u.op).toFunctor.obj (elt a)) =
    ⟨𝟙 (p.obj a), (F.mapId (op (p.obj a))).inv.toNatTrans.app (elt a)⟩
  composition {a b c : E} (f : a ⟶ b) (g : b ⟶ c) :
    (⟨p.map (f ≫ g), fibre (f ≫ g)⟩ :
      Σ u : p.obj a ⟶ p.obj c, elt a ⟶ (F.map u.op).toFunctor.obj (elt c)) =
    ⟨p.map f ≫ p.map g, fibre f ≫ (F.map (p.map f).op).toFunctor.map (fibre g) ≫
      (F.mapComp (p.map g).op (p.map f).op).inv.toNatTrans.app (elt c)⟩
  triangle {a b : E} {f g : a ⟶ b} (τ : f ⟶ g) :
    fibre f ≫ (F.map₂ (op2 (p.map₂ τ))).toNatTrans.app (elt b) = fibre g
  lift {a b : E} (f g : a ⟶ b) (α : p.map f ⟶ p.map g) :
    fibre f ≫ (F.map₂ (op2 α)).toNatTrans.app (elt b) = fibre g →
      ∃! τ : f ⟶ g, p.map₂ τ = α

/-- Is there one intrinsic notion of terminality making (X, id_X) terminal
in every lax slice and characterizing representability by the existence
of a terminal object in every bicategory of elements? -/
theorem main :
    ∃ T : ∀ (E : Type) [Bicategory.{0, 0} E], E → Prop,
      (∀ (B : Type) [Bicategory.{0, 0} B] (X : B)
          (E : Type) [Bicategory.{0, 0} E] (s : Elements (Bicategory.yoneda.obj X) E)
          (e : E), (⟨s.p.obj e, s.elt e⟩ : Σ b : B, b ⟶ X) = ⟨X, 𝟙 X⟩ → T E e) ∧
      (∀ (B : Type) [Bicategory.{0, 0} B] (F : Bᵒᵖ ⥤ᵖ Cat.{0, 0})
          (E : Type) [Bicategory.{0, 0} E] (_ : Elements F E),
          Representable F ↔ ∃ e : E, T E e) := by
  sorry

end OMA.S_mo_383941_c2
