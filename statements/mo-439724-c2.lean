-- corrects: mo-439724
import Mathlib

/-!
# 线序空间的连续闭像
https://mathoverflow.net/questions/439724

用目标空间自身的滤子刻画这类空间。滤子两两不可比较，且可线性排列，
使每个滤子都有一组基，基中每个集合在这列滤子中出现的位置构成凸集。
闭包由这些滤子的极限和相交条件完全决定。
-/

namespace OMA.S_mo_439724_c2
open Set Filter Topology

def OrderedFilterBasis {I Y : Type} [LinearOrder I] (p : I → Filter Y) : Prop :=
  (∀ i, (p i).NeBot) ∧
  (∀ i j, i ≠ j → ∃ s ∈ p i, s ∉ p j) ∧
  ∀ i, ∀ s ∈ p i, ∃ t ∈ p i, t ⊆ s ∧ OrdConnected {j | t ∈ p j}

theorem main :
    ∀ (Y : Type) [TopologicalSpace Y],
      (∃ (X : Type) (_ : LinearOrder X) (_ : TopologicalSpace X) (_ : OrderTopology X)
        (f : X → Y), Continuous f ∧ IsClosedMap f ∧ Function.Surjective f) ↔
      (∃ (I : Type) (_ : LinearOrder I) (p : I → Filter Y) (l : I → Y),
        T4Space Y ∧ (∃ d : Y → I, ∀ i, ∀ s ∈ p i, {y | s ∈ p (d y)} ∈ p i) ∧
        OrderedFilterBasis p ∧ (∀ i, p i ≤ 𝓝 (l i)) ∧
        ∀ (A : Set Y) (y : Y), y ∈ closure A ↔
          ∃ i, l i = y ∧ ∀ s ∈ p i, (s ∩ A).Nonempty) := by sorry

end OMA.S_mo_439724_c2
