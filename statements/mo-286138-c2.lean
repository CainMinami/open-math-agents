-- corrects: mo-286138
import Mathlib

/-!
# 自由预有限群的商与自由预有限核

原题 https://mathoverflow.net/questions/286138 ，参见 Dan Haran 的肯定回答。
此处采用 Melnikov–Chatzidakis 对无限秩自由预有限群的等价刻画
（D. Harbater, *Patching and Galois theory*, Theorem 5.1.7，
https://www2.math.upenn.edu/~harbater/patchca.pdf#page=83 ）。
对同一个无限基数 m，每个非平凡有限嵌入问题恰有 m 个连续满射解。
这里包括不分裂的嵌入问题。

连续满射从紧群到 Hausdorff 群自动是商映射。其核取子空间拓扑，
是闭正规子群。下述加强版 Q1 还要求两自由预有限群有相同的无限秩。
因此 Q2 所假定的否定情形不会发生，此种表示不对 G 另加上同调限制。
-/

namespace OMA.S_mo_286138_c2

open Cardinal Function

/-- 有限嵌入问题的所有连续满射解。 -/
def ProperSolutions {P A B : Type} [Group P] [TopologicalSpace P]
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (α : P →ₜ* A) (β : B →* A) :=
  { γ : P →ₜ* B // Surjective γ ∧ ∀ x, β (γ x) = α x }

/-- 用有限嵌入问题刻画预有限群 P 的无限秩自由性。 -/
def FreeProfiniteOfRank (P : Type) [Group P] [TopologicalSpace P] (m : Cardinal.{0}) : Prop :=
  IsTopologicalGroup P ∧ CompactSpace P ∧ TotallyDisconnectedSpace P ∧ ℵ₀ ≤ m ∧
    ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B]
      [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
      (α : P →ₜ* A) (β : B →* A),
      Surjective α → Surjective β → ¬ Injective β → #(ProperSolutions α β) = m

/-- 每个预有限群都具有自由预有限表示，且核也是同秩的自由预有限群。 -/
theorem main :
    ∀ G : ProfiniteGrp.{0}, ∃ (F : ProfiniteGrp.{0}) (N : Subgroup F) (_ : N.Normal)
      (m : Cardinal.{0}), IsClosed (N : Set F) ∧ FreeProfiniteOfRank F m ∧
        FreeProfiniteOfRank N m ∧ Nonempty ((F ⧸ N) ≃ₜ* G) := by
  sorry

end OMA.S_mo_286138_c2
