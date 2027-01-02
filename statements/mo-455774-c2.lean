-- corrects: mo-455774
import Mathlib

namespace OMA.S_mo_455774_c2

open scoped Pointwise ENNReal

/-!
MathOverflow 455774. 对给定有限生成集，按群的导出长度定量改进自由群上界。
多循环群采用等价刻画，即可解且每个子群有限生成。
-/

def Polycyclic (G : Type) [Group G] : Prop :=
  Group.IsSolvable G ∧ ∀ H : Subgroup G, H.FG

noncomputable def derivedLength (G : Type) [Group G] (h : Polycyclic G) : ℕ := by
  classical
  exact Nat.find h.1.solvable

/-- 无向 Cayley 图中互异的非平凡方向。 -/
noncomputable def directions {G : Type} [Group G] (S : Finset G) : Finset G := by
  classical
  exact (S ∪ S⁻¹).erase 1

/-- 用单位元补齐长度，取半径 n 的闭球。 -/
noncomputable def ball {G : Type} [Group G] (S : Finset G) (n : ℕ) : Finset G := by
  classical
  exact (insert 1 (directions S)) ^ n

noncomputable def conjugacyRate {G : Type} [Group G] (S : Finset G) : EReal := by
  classical
  exact ExpGrowth.expGrowthSup fun n ↦
    (((ball S n).image ConjClasses.mk).card : ℝ≥0∞)

/-- 设 d 是导出长度，q 是每一步不立即折返的选择数。
在长度 L = 6 · 4^(d-1) 的每一段中，至少两种选择有相同终点。
因此对数共轭增长率至多为 log(q^L - 1) / L，严格小于 log q。 -/
theorem main :
    ∀ (G : Type) [Group G] (S : Finset G) (h : Polycyclic G),
      ¬ Group.IsVirtuallyNilpotent G →
      Subgroup.closure (S : Set G) = ⊤ →
      let q := (directions S).card - 1
      let L : ℕ := 6 * 4 ^ (derivedLength G h - 1)
      (L : EReal) * conjugacyRate S ≤ ENNReal.log ((q ^ L - 1 : ℕ) : ℝ≥0∞) ∧
      ENNReal.log ((q ^ L - 1 : ℕ) : ℝ≥0∞) < (L : EReal) * ENNReal.log (q : ℝ≥0∞) := by
  sorry

end OMA.S_mo_455774_c2
