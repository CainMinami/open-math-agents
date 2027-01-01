-- corrects: mo-119255
import Mathlib

/-!
# Almost-isomorphic groups
Stefan Kohl, https://mathoverflow.net/questions/119255/almost-isomorphic-groups

固定第一因子 G，用其自同态的核和像给出弱分类。参数筛选和参数之间的
判等只用 G 内部的数据。第一部分枚举全部伙伴的同构类，第二部分消除
枚举中的重复。这里不要求判据是可计算的。
-/

namespace OMA.S_mo_119255_c2

def Partners (G H : Type) [Group G] [Group H] : Prop :=
  IsEmpty (G ≃* H) ∧
  (∃ p : G →* H, Function.Surjective p) ∧
  (∃ q : H →* G, Function.Surjective q) ∧
  (∃ i : G →* H, Function.Injective i) ∧
  (∃ j : H →* G, Function.Injective j)

def Admissible {G : Type} [Group G] (f : G →* G) : Prop :=
  (∃ i : G →* G, Function.Injective i ∧ i.range ≤ f.range) ∧
  (∃ p : G →* G, Function.Surjective p ∧ f.ker ≤ p.ker) ∧
  (∀ p : G →* G, Function.Surjective p → f.ker ≠ p.ker)

theorem main :
    ∀ (G : Type) [Group G],
      (∀ (H : Type) [Group H], Partners G H ↔
        ∃ f : G →* G, Admissible f ∧ Nonempty (H ≃* f.range)) ∧
      (∀ f g : G →* G, Nonempty (f.range ≃* g.range) ↔
        ∃ t : G →* G, t.ker = f.ker ∧ t.range = g.range) := by
  sorry

end OMA.S_mo_119255_c2
