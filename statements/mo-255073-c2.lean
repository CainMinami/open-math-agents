-- corrects: mo-255073
import Mathlib

/-!
# 有限群自同构的不动点子群何时构成子格

原题 https://mathoverflow.net/questions/255073

用 Aut(G) 在 G 上的自然作用给出两个有限的结构判据。令 A(S) 为 S 的逐点稳定子。
第一条在 Aut(G) 内检验子群覆盖。所有 A(S) 中，每个成员都不能被其中严格小于
它的成员覆盖。第二条只检验极小依赖。若 S 对 A(S) ≤ A({y}) 是极小的，
则 y 必须能由单点稳定子包含关系给出的元素生成。加入单位元使空依赖也包括在内。

这两条只用稳定子之间的包含、覆盖及 G 中的子群生成，不需要列出单个自同构的
不动点子群并对它们配对。第一条单独刻画交封闭，在此前提下第二条刻画并封闭。
这里子群格的并是由并集生成的子群。
-/

namespace OMA.S_mo_255073_c2

variable {G : Type} [Group G]

def fixedSubgroup (f : MulAut G) : Subgroup G :=
  f.toMonoidHom.eqLocus (MonoidHom.id G)

def stab (s : Set G) : Subgroup (MulAut G) :=
  fixingSubgroup (MulAut G) s

def noCover (G : Type) [Group G] : Prop :=
  ∀ A ∈ Set.range (stab (G := G)),
    ¬ (A : Set (MulAut G)) ⊆
      ⋃ B ∈ {B ∈ Set.range (stab (G := G)) | B < A}, (B : Set (MulAut G))

def unaryGeneration (G : Type) [Group G] : Prop :=
  ∀ (s : Set G) (y : G), Minimal (fun t : Set G => stab t ≤ stab {y}) s →
    y ∈ Subgroup.closure {z : G | ∃ x ∈ insert (1 : G) s, stab {x} ≤ stab {z}}

theorem main :
    ∀ (G : Type) [Group G] [Finite G],
      IsSublattice (Set.range (fixedSubgroup (G := G))) ↔
        noCover G ∧ unaryGeneration G := by sorry

end OMA.S_mo_255073_c2
