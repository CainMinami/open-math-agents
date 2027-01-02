-- corrects: mo-432995
import Mathlib

/-!
# ℓ¹ 单位球上 Minkowski 第二定理的改进

https://mathoverflow.net/questions/432995

任给 A > 0，当维数充分大时，所有满秩整子格都满足原上界除以 A 后的不等式。
Fin n 中的下标 i 对应第 i+1 个逐次极小值，所取下确界遍历所有
使球内格点张成空间的维数至少为 i+1 的非负半径。
-/

namespace OMA.S_mo_432995_c2

open Filter MeasureTheory
noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def taxicab {n : ℕ} (x : Space n) : ℝ := ∑ i, |x i|

def crossPolytope (n : ℕ) : Set (Space n) := {x | taxicab x ≤ 1}

def minimumAt {n : ℕ} (L : Submodule ℤ (Space n)) (i : Fin n) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ i.val < Module.finrank ℝ
    (Submodule.span ℝ {x : Space n | x ∈ L ∧ taxicab x ≤ r})}

theorem main :
    ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop,
      ∀ (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L],
      (∀ x ∈ L, ∀ i, ∃ z : ℤ, x i = (z : ℝ)) →
      A * (∏ i, minimumAt L i) * volume.real (crossPolytope n) ≤
        2 ^ n * ZLattice.covolume L := by sorry

end
end OMA.S_mo_432995_c2
