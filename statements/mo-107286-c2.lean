-- corrects: mo-107286
import Mathlib

/-!
# 高阶扩张的零类判据
https://mathoverflow.net/questions/107286

将长正合列在各个像处分解成短正合列，从右向左读。
判据只涉及原阿贝尔范畴中的满态射、核与交换图。
-/

namespace OMA.S_mo_107286_c2

open CategoryTheory Abelian Limits

universe u v w

/-- 从右端 U 到左端 V 的 n 重扩张。 -/
inductive Chain {C : Type u} [Category.{v} C] [Abelian C] : ℕ → C → C → Type (max u v) where
  | one (S : ShortComplex C) (h : S.ShortExact) : Chain 1 S.X₃ S.X₁
  | step {n : ℕ} {V : C} (S : ShortComplex C) (h : S.ShortExact)
      (t : Chain n S.X₁ V) : Chain (n+1) S.X₃ V

/-- 各短正合列的 Yoneda 积。 -/
noncomputable def Chain.cls {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {n : ℕ} {U V : C} (t : Chain n U V) : Ext.{w} U V n :=
  match t with
  | .one _ h => h.extClass
  | .step _ h s => h.extClass.comp s.cls (add_comm 1 _)

/-- 在右端给定 x。每一步选取满态射 p 和到原序列的交换图，
再沿核之间的态射 b 继续。最左一步必须能直接提升，故拉回的
短正合列分裂。取 x 为恒等时，这给出了一个最左段分裂的扩张
到原扩张的链映射，两端均为恒等。 -/
def Chain.HasLift {C : Type u} [Category.{v} C] [Abelian C]
    {n : ℕ} {U V : C} (t : Chain n U V) : ∀ (X : C), (X ⟶ U) → Prop :=
  match t with
  | .one S _ => fun X x => ∃ a : X ⟶ S.X₂, a ≫ S.g = x
  | .step S _ s => fun X x =>
      ∃ (P : C) (p : P ⟶ X) (_ : Epi p) (a : P ⟶ S.X₂) (b : kernel p ⟶ S.X₁),
        a ≫ S.g = p ≫ x ∧ b ≫ S.f = kernel.ι p ≫ a ∧ s.HasLift (kernel p) b

theorem main : ∀ {C : Type*} [Category C] [Abelian C] {n : ℕ} {U V : C}
    (t : Chain (n + 2) U V), letI := HasExt.standard C
    t.cls = 0 ↔ t.HasLift U (𝟙 U) := by sorry

end OMA.S_mo_107286_c2
