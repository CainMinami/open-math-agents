-- corrects: mo-256466
import Mathlib

/-!
固定值域时，构造 Mac Lane 的带参数伴随。值域变化时，把各纤维的对象
放进同一个范畴，允许沿底态射作任意带比较映射的换基。对切片范畴，
可取 T 为拉回，比较映射由乘积投影的拉回同构给出，h 为拉回后的态射。
此时全局右伴随对象的函子性同时给出截面的限制和纤维内的作用。
-/
namespace OMA.S_mo_256466_c2
open CategoryTheory

section
variable {I A : Type*} [Category I] [Category A]
  {B : I → Type*} [∀ i, Category (B i)] (L : ∀ i, A ⥤ B i)

structure Total (L : ∀ i, A ⥤ B i) where
  idx : I
  val : B idx

structure Change (x y : Total L) where
  base : y.idx ⟶ x.idx
  T : B x.idx ⥤ B y.idx
  s : L y.idx ⟶ L x.idx ⋙ T
  h : T.obj x.val ⟶ y.val

instance totalCategory : Category (Total L) where
  Hom := Change L
  id x := ⟨𝟙 _, 𝟭 _, 𝟙 (L x.idx), 𝟙 _⟩
  comp f g := ⟨g.base ≫ f.base, f.T ⋙ g.T,
    g.s ≫ Functor.whiskerRight f.s g.T, g.T.map f.h ≫ g.h⟩
  id_comp := by
    intro x y f
    cases f
    congr 1 <;> first | rfl | ext <;> simp | simp
  comp_id := by
    intro x y f
    cases f
    congr 1 <;> first | rfl | ext <;> simp | simp
  assoc := by
    intro w x y z f g k
    congr 1 <;> first | rfl | ext <;> simp | simp

end

theorem main :
    (∀ (I A D : Type*) [Category I] [Category A] [Category D]
      (F : I ⥤ A ⥤ D), (∀ i, (F.obj i).IsLeftAdjoint) →
      ∃ G : Iᵒᵖ ⥤ D ⥤ A, Nonempty (F ⊣₂ G)) ∧
    (∀ (I A : Type*) [Category I] [Category A]
      (B : I → Type*) [∀ i, Category (B i)] (L : ∀ i, A ⥤ B i),
      (∀ i, (L i).IsLeftAdjoint) →
      ∃ R : Total L ⥤ A, ∃ e : ∀ (a : A) (x : Total L),
        ((L x.idx).obj a ⟶ x.val) ≃ (a ⟶ R.obj x),
      (∀ {a b : A} (u : a ⟶ b) (x : Total L) (v : (L x.idx).obj b ⟶ x.val),
        e a x ((L x.idx).map u ≫ v) = u ≫ e b x v) ∧
      (∀ (a : A) {x y : Total L} (f : Change L x y) (v : (L x.idx).obj a ⟶ x.val),
        e a y (f.s.app a ≫ f.T.map v ≫ f.h) = e a x v ≫ R.map f)) := by sorry
end OMA.S_mo_256466_c2
