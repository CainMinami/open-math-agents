-- corrects: mo-201838
import Mathlib

/-!
# 用生成元、关系和指定极限呈示范畴

原题 https://mathoverflow.net/questions/201838

固定对象集。每个指标指定一个图式的生成图、顶点在呈示中的像、锥顶和各投影。
沿生成边交换就等价于沿所有路径交换。关系采用恒等与二元复合的形式，
长路径可逐段引入辅助生成元。给定小范畴中的对象赋值时，可取各对像之间的
Hom 作为下述模型的态射集。因此保持生成元的映射正是固定该对象赋值的函子。
加入任意新生成元后同一构造仍适用。这里不要求所得范畴的态射集有限。
-/

namespace OMA.S_mo_201838_c2

structure Sketch where
  V : Type
  E : V → V → Type
  ids : ∀ x, E x x → Prop
  rel : ∀ {x y z}, E x y → E y z → E x z → Prop
  I : Type
  J : I → Type
  D : ∀ i, J i → V
  apex : I → V
  leg : ∀ i j, E (apex i) (D i j)
  arrow : ∀ i (j k : J i), E (D i j) (D i k) → Prop

structure Data (S : Sketch) where
  Hom : S.V → S.V → Type
  unit : ∀ x, Hom x x
  mul : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  gen : ∀ {x y}, S.E x y → Hom x y

variable {S : Sketch}

def Compatible (A : Data S) (i : S.I) (x : S.V)
    (f : ∀ j, A.Hom x (S.D i j)) : Prop :=
  ∀ j k e, S.arrow i j k e → A.mul (f j) (A.gen e) = f k

structure Model (S : Sketch) extends Data S where
  left : ∀ {x y} (f : Hom x y), mul (unit x) f = f
  right : ∀ {x y} (f : Hom x y), mul f (unit y) = f
  assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    mul (mul f g) h = mul f (mul g h)
  idEq : ∀ x e, S.ids x e → gen e = unit x
  compEq : ∀ {x y z} (e : S.E x y) (d : S.E y z) (c : S.E x z),
    S.rel e d c → mul (gen e) (gen d) = gen c
  cone : ∀ i, Compatible toData i (S.apex i) (fun j => gen (S.leg i j))
  limit : ∀ i x (f : ∀ j, Hom x (S.D i j)), Compatible toData i x f →
    ∃! u : Hom x (S.apex i), ∀ j, mul u (gen (S.leg i j)) = f j

def Preserves (A B : Model S) (F : ∀ x y, A.Hom x y → B.Hom x y) : Prop :=
  (∀ x, F x x (A.unit x) = B.unit x) ∧
  (∀ x y z (f : A.Hom x y) (g : A.Hom y z),
    F x z (A.mul f g) = B.mul (F x y f) (F y z g)) ∧
  (∀ x y (e : S.E x y), F x y (A.gen e) = B.gen e)

theorem main : ∀ S : Sketch, ∃ A : Model S, ∀ B : Model S,
    ∃! F : ∀ x y, A.Hom x y → B.Hom x y, Preserves A B F := by sorry

end OMA.S_mo_201838_c2
