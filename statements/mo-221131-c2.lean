-- corrects: mo-221131
import Mathlib

/-!
# 转置积、关联代数与 Gleason 的扭曲直积

原题 https://mathoverflow.net/questions/221131 末尾询问两种构造的联系。
Stanley, Enumerative Combinatorics I, 第一版习题 3.7(c)，第二版习题
3.10(c) 解答及图 3.70–3.71，给出覆盖的例子，未规定一般定义。这里用沿
可比对相容的纤维序同构描述扭曲直积。图中 B 是 V 形偏序，C 是其对偶，
沿底部四边形的一条通向右侧极大点的边交换 V 的两支，其余边取恒等。
相容性只对链要求，允许沿锯齿回路的非平凡置换。

本题给出一个具体的肯定回答。先证明原帖评论中 Benjamin Steinberg 提出的
包络代数解释，给出有限情形下整个转置积上关联代数的张量分解。
在可比对上，双边乘法使非零系数能沿转置积向下传递。
对任意局部有限偏序，所有下集恰是双边理想的支集，支集精确决定哪些
函数可在任意有限组坐标上由理想中的元素插值。对有限偏序这给出整个
双边理想格的序同构。无限离散偏序的有限支集理想与全环支集相同，
故一般情形须区分有限插值和理想成员关系。

扭曲直积的纤维对偶化保持受限转置积，显式同构通过传递后交换纤维端点
实现。因而在有限情形，两个关联代数的双边理想格按这一端点公式对应。
-/

namespace OMA.S_mo_221131_c2

open OrderDual

abbrev Seg (P : Type) [PartialOrder P] :=
  {p : P × Pᵒᵈ // p.1 ≤ ofDual p.2}

variable {P K : Type} [PartialOrder P] [Field K]

def coeff (f : IncidenceAlgebra K P) (p : Seg P) : K :=
  f p.val.1 (ofDual p.val.2)

abbrev Ideals (K P : Type) [Field K] [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] := TwoSidedIdeal (IncidenceAlgebra K P)

def supp [LocallyFiniteOrder P] [DecidableEq P] (I : Ideals K P) : Set (Seg P) :=
  {p | ∃ f ∈ I, coeff f p ≠ 0}

structure Twist (A B : Type) [PartialOrder A] [PartialOrder B] where
  tr : A → A → B ≃o B
  ident : ∀ a x, tr a a x = x
  comp : ∀ {a b c}, a ≤ b → b ≤ c → ∀ x, tr b c (tr a b x) = tr a c x

variable {A B : Type} [PartialOrder A] [PartialOrder B]

def Twist.reverse (T : Twist A B) : Twist A Bᵒᵈ where
  tr a b := (T.tr a b).dual
  ident a x := congrArg toDual (T.ident a (ofDual x))
  comp h k x := congrArg toDual (T.comp h k (ofDual x))

structure Total (T : Twist A B) where
  base : A
  fiber : B

instance (T : Twist A B) : PartialOrder (Total T) where
  le p q := p.base ≤ q.base ∧ T.tr p.base q.base p.fiber ≤ q.fiber
  le_refl p := ⟨le_rfl, (T.ident _ _).le⟩
  le_trans p q r h k := by
    refine ⟨h.1.trans k.1, ?_⟩
    rw [← T.comp h.1 k.1]
    exact ((T.tr _ _).monotone h.2).trans k.2
  le_antisymm := by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨hab,hx⟩ ⟨hba,hy⟩
    obtain rfl : a = b := le_antisymm hab hba
    change T.tr a a x ≤ y at hx
    change T.tr a a y ≤ x at hy
    rw [T.ident] at hx hy
    rw [le_antisymm hx hy]

/-- 沿底区间把右端点拉回左边，把左端点推到右边。 -/
def exchange (T : Twist A B) (u v : Total T) : Total T.reverse × (Total T.reverse)ᵒᵈ :=
  (⟨u.base, toDual ((T.tr u.base v.base).symm v.fiber)⟩,
   toDual ⟨v.base, toDual (T.tr u.base v.base u.fiber)⟩)

open scoped TensorProduct

theorem main :
    (∀ (P K : Type) [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [Field K]
        [DecidableLE P] [Finite P],
      ∃ Φ : (IncidenceAlgebra K P ⊗[K] (IncidenceAlgebra K P)ᵐᵒᵖ) ≃ₐ[K]
          IncidenceAlgebra K (P × Pᵒᵈ),
        ∀ (f g : IncidenceAlgebra K P) (x y : P × Pᵒᵈ),
          Φ (f ⊗ₜ[K] MulOpposite.op g) x y = f x.1 y.1 * g (ofDual y.2) (ofDual x.2)) ∧
    (∀ (P K : Type) [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [Field K],
      (∀ p q : Seg P, p ≤ q ↔ ∀ I : Ideals K P, q ∈ supp I → p ∈ supp I) ∧
      (∀ D : LowerSet (Seg P), ∃ I : Ideals K P, supp I = (D : Set (Seg P))) ∧
      (∀ (I : Ideals K P) (f : IncidenceAlgebra K P),
        (∀ p, coeff f p ≠ 0 → p ∈ supp I) ↔
        ∀ s : Finset (Seg P), ∃ g ∈ I, ∀ p ∈ s, coeff g p = coeff f p) ∧
      (Finite P → ∃ e : Ideals K P ≃o LowerSet (Seg P),
        ∀ I, (e I : Set (Seg P)) = supp I)) ∧
    (∀ (A B : Type) [PartialOrder A] [PartialOrder B] (T : Twist A B),
      ∃ e : Seg (Total T) ≃o Seg (Total T.reverse),
        (∀ p, (e p).val = exchange T p.val.1 (ofDual p.val.2)) ∧
        ∀ (K : Type) [Field K] [Finite A] [Finite B]
          [LocallyFiniteOrder (Total T)] [DecidableEq (Total T)]
          [LocallyFiniteOrder (Total T.reverse)] [DecidableEq (Total T.reverse)],
          ∃ E : Ideals K (Total T) ≃o Ideals K (Total T.reverse),
            ∀ I p, e p ∈ supp (E I) ↔ p ∈ supp I) := by sorry

end OMA.S_mo_221131_c2
