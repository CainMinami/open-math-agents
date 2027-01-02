-- corrects: mo-173146
import Mathlib

/-!
MathOverflow 173146，Milliet《A remark on Cantor derivative》定理 4 的紧致、度一归纳步骤。
用点秩描述 Cantor–Bendixson 导集，第 β 层为 {x | β ≤ r x}。
下面的等价式说第 β+1 层正是第 β 层的聚点集，零层和极限层由序关系自动给出。
两边第 α 层各剩一点，所以空间的秩都是 α+1，度都是一。

按任意给定的两边点的联合枚举逐项往返。每一步把当前尚未覆盖的非顶点放进
新块，并在另一边配一个同秩的块。已覆盖的点及顶点允许空步。这里直接列出
拆细后实际配对的闭开块和局部同胚。取偶数项枚举 X、奇数项枚举 Y，
偶数步用 f n，奇数步用 (f n).symm，就得到交替的构造。
https://mathoverflow.net/questions/173146
-/

namespace OMA.S_mo_173146_c2

open Set Function

def IsCBRank {X : Type} [TopologicalSpace X] (r : X → Ordinal.{0}) : Prop :=
  ∀ (x : X) (β : Ordinal.{0}), β < r x ↔
    ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ U, y ≠ x ∧ β ≤ r y

def Peak {X : Type} (r : X → Ordinal.{0}) (U : Set X) (a : Ordinal.{0}) (p : X) : Prop :=
  p ∈ U ∧ r p = a ∧ ∀ x ∈ U, x ≠ p → r x < a

theorem main : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [Countable X] [Countable Y] [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (r : X → Ordinal.{0}) (t : Y → Ordinal.{0}) (α : Ordinal.{0}) (p : X) (q : Y),
    IsCBRank r → IsCBRank t → Peak r univ α p → Peak t univ α q →
    ∀ s : ℕ → X ⊕ Y, Function.Surjective s →
    ∃ (e : X ≃ₜ Y) (U : ℕ → Set X) (V : ℕ → Set Y) (f : ∀ n, U n ≃ₜ V n),
      e p = q ∧ (∀ x, t (e x) = r x) ∧
      (∀ n (x : U n), e x = f n x) ∧
      Pairwise (Disjoint on U) ∧ Pairwise (Disjoint on V) ∧
      (⋃ n, U n) = {p}ᶜ ∧ (⋃ n, V n) = {q}ᶜ ∧
      ∀ n, IsClopen (U n) ∧ IsClopen (V n) ∧ e '' U n = V n ∧
        Sum.elim (fun x => x = p ∨ ∃ i ≤ n, x ∈ U i)
          (fun y => y = q ∨ ∃ i ≤ n, y ∈ V i) (s n) ∧
        (U n = ∅ ∨ ∃ β < α, ∃ x y, Peak r (U n) β x ∧ Peak t (V n) β y ∧
          (s n = Sum.inl x ∨ s n = Sum.inr y)) := by sorry

end OMA.S_mo_173146_c2
