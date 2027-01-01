-- corrects: mo-429378
import Mathlib

/-!
# 普通图移除方法在四项等差数列处的障碍

原题 https://mathoverflow.net/questions/429378 及提问者的补充评论。

考虑 Ruzsa–Szemerédi 证明的直接推广。图案 H 可以是任意有限简单图。
每个顶点对应一个部 X，副本在每部选一个点。四条不同的边分别读取四个数，
读数只依赖该边的两个端点，可以是任意函数。允许任意辅助边及任意部间图。
每个副本的读数须构成 4-AP。对整数及模大于 3 的素数的剩余类均适用。

把要保留的平凡数列副本记作 S。只保留它们用到的边，所得图的全部副本
恰为 copies H S。这样也覆盖了原宿主图有额外边的情形。
通常希望 S 含正密度的边不交副本，而所有平凡数列副本只占消失的比例，
从而由图移除引理得到非平凡数列。

有限计数界说明，若全部副本密度为 ρ，就能保留至少 ρ² |X|² 个
边不交副本，使重新组合出来的所有副本仍然平凡。由此推出，普通图移除引理
等价于在这些标记下保证平凡副本有正密度的版本。故上述策略在 4-AP 处失效。

四面体编码可参见 Yufei Zhao 的 MIT 18.225 讲义中关于超图移除引理的构造。
最后给出三元超图为何能绕过障碍。对有限交换群 A 的任意子集 D，四面体的
四个面能读出 D 中的四项数列。平凡副本恰为 |D| |A|² 个，彼此边不交。
当 D 密度有正下界时，它们占 |A|³ 的正比例，却至多占 |A|⁴ 的 1/|A|。
这正是用三元超图移除引理强迫非平凡数列所需的计数。

这里讨论的是通过边读数把图副本转成数列的移除证明，不对其他证明方法作断言。
-/

namespace OMA.S_mo_429378_c2

open Finset

variable {V X A : Type}

def IsGraph (H : Set (Set V)) : Prop :=
  ∀ e ∈ H, ∃ u v : V, u ≠ v ∧ e = {u, v}

/-- 每条图案边在不同副本中使用不同的宿主边。 -/
def Packed (H : Set (Set V)) (S : Finset (V → X)) : Prop :=
  ∀ e ∈ H, ∀ x ∈ S, ∀ y ∈ S, Set.EqOn x y e → x = y

open Classical in
noncomputable def copies [Fintype V] [Fintype X] (H : Set (Set V))
    (S : Finset (V → X)) : Finset (V → X) :=
  univ.filter fun x => ∀ e ∈ H, ∃ y ∈ S, Set.EqOn x y e

def Diagonal (l : Fin 4 → A) : Prop := ∀ i, l i = l 0

def FourAP [AddCommGroup A] (l : Fin 4 → A) : Prop :=
  ∃ a d : A, ∀ i : Fin 4, l i = a + i.val • d

/-- 四个位置各由一条边决定。 -/
def ReadsEdges (m : Fin 4 ↪ Set V) (L : (V → X) → Fin 4 → A) : Prop :=
  ∀ i x y, Set.EqOn x y (m i) → L x i = L y i

open Classical in
/-- 分部图移除引理的边不交副本表述。 -/
def GraphRemoval [Fintype V] (H : Set (Set V)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (X : Type) [Fintype X] [Nonempty X] (S : Finset (V → X)), Packed H S →
      ε * (Fintype.card X : ℝ)^2 ≤ S.card →
      δ * (Fintype.card (V → X) : ℝ) ≤ (copies H S).card

open Classical in
theorem main : (∀ (V : Type) [Fintype V] (H : Set (Set V)), IsGraph H →
    ∀ m : Fin 4 ↪ Set V, (∀ i, m i ∈ H) →
    (∀ (X A : Type) [Fintype X] [Nonempty X] [AddCommGroup A],
      Function.Injective (fun d : A => 2 • d) →
      Function.Injective (fun d : A => 3 • d) →
      ∀ (S : Finset (V → X)) (L : (V → X) → Fin 4 → A),
      Packed H S → ReadsEdges m L → (∀ x ∈ S, Diagonal (L x)) →
      (∀ x ∈ copies H S, FourAP (L x)) →
      ∃ T ⊆ S, (copies H S).card ^ 2 * Fintype.card X ^ 2 ≤
        T.card * Fintype.card (V → X) ^ 2 ∧ ∀ x ∈ copies H T, Diagonal (L x)) ∧
    (GraphRemoval H ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (X A : Type) [Fintype X] [Nonempty X] [AddCommGroup A],
      Function.Injective (fun d : A => 2 • d) →
      Function.Injective (fun d : A => 3 • d) →
      ∀ (S : Finset (V → X)) (L : (V → X) → Fin 4 → A),
      Packed H S → ReadsEdges m L → (∀ x ∈ S, Diagonal (L x)) →
      (∀ x ∈ copies H S, FourAP (L x)) →
      ε * (Fintype.card X : ℝ)^2 ≤ S.card →
      δ * (Fintype.card (V → X) : ℝ) ≤
        ((copies H S).filter fun x => Diagonal (L x)).card)) ∧
    (∃ m : Fin 4 ↪ Set (Fin 4), (∀ i, m i = {j | j ≠ i}) ∧
      ∀ (A : Type) [Fintype A] [AddCommGroup A] (D : Finset A),
      ∃ (S : Finset (Fin 4 → A)) (L : (Fin 4 → A) → Fin 4 → A),
        Packed (Set.range m) S ∧ ReadsEdges m L ∧
        S.card = D.card * Fintype.card A ^ 2 ∧
        ∀ x ∈ copies (Set.range m) S, FourAP (L x) ∧
          (∀ i, L x i ∈ D) ∧ (Diagonal (L x) ↔ x ∈ S)) := by
  sorry

end OMA.S_mo_429378_c2
