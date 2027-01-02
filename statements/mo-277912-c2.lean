-- corrects: mo-277912
import Mathlib

namespace OMA.S_mo_277912_c2

abbrev Idx (n r : ℕ) := Fin 3 × Fin r × Fin n

/-! 每列在同一大块中只读取 r 个对角元，在另外两个大块中读取 2rn 个元素。
上界只需这些列和与一个行列式，无需计算任何余子式。 -/
noncomputable def columnMass {n r : ℕ} (A : Matrix (Idx n r) (Idx n r) ℂ)
    (k : Idx n r) : ℝ :=
  ∑ b : Fin 3, ∑ a : Fin r,
    if b = k.1 then ‖A (b, a, k.2.2) k‖ else ∑ t : Fin n, ‖A (b, a, t) k‖

noncomputable def frobeniusNorm {n r : ℕ} (A : Matrix (Idx n r) (Idx n r) ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)

theorem main : ∀ (n r : ℕ) (A : Matrix (Idx n r) (Idx n r) ℂ),
    (∀ i j, i.1 = j.1 → i.2.2 ≠ j.2.2 → A i j = 0) → A.det ≠ 0 →
    frobeniusNorm A⁻¹ ≤ Real.sqrt
      (∑ i, ((∏ k ∈ Finset.univ.erase i, columnMass A k) / ‖A.det‖) ^ 2) := by
  sorry

end OMA.S_mo_277912_c2
