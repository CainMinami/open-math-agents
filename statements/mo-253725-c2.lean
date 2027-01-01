-- corrects: mo-253725
import Mathlib

/-! MathOverflow 253725 中 Geoff Robinson 给出的两个有限群刻画。
第二个商群的导出列在第二步消失，即该商群为亚交换群。 -/
namespace OMA.S_mo_253725_c2

/-- Fitting 子群由所有幂零正规子群生成。 -/
def fitting (G : Type) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

instance (G : Type) [Group G] : (fitting G).Normal :=
  Subgroup.sSup_normal _ (fun _ h => h.1)

theorem main : ∀ (G : Type) [Group G] [Finite G],
    ((Group.IsSolvable G ∧ Group.IsNilpotent (commutator G)) ↔
      IsMulCommutative (G ⧸ fitting G)) ∧
    ((Group.IsSolvable G ∧ Group.IsNilpotent (commutator G)) ↔
      derivedSeries (G ⧸ frattini G) 2 = ⊥) := by sorry

end OMA.S_mo_253725_c2
