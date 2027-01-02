import OMAStatements.S_arxiv_2602_00984_c2
import Mathlib

namespace P260200984

open OMA.S_arxiv_2602_00984_c2 AddMonoidAlgebra

/-- `dimT` as an additive map. -/
noncomputable def dimTHom : AddMonoidAlgebra ℤ (Fin 4 → ℤ) →+ ℤ where
  toFun := dimT
  map_zero' := by
    unfold dimT
    simp
  map_add' f g := by
    unfold dimT
    rw [coeff_add, Finsupp.sum_add_index']
    · intro v; simp
    · intro v a b; split_ifs <;> simp

theorem dimT_single (v : Fin 4 → ℤ) (r : ℤ) :
    dimT (AddMonoidAlgebra.single v r) = if TFixed v then r else 0 := by
  unfold dimT
  rw [coeff_single, Finsupp.sum_single_index]
  simp

theorem expand (μ : YoungDiagram) (v : Fin 4 → ℤ) :
    mono v * Z μ * Zdual μ =
      ∑ p ∈ μ.cells ×ˢ μ.cells, AddMonoidAlgebra.single (v + ex p.1 + -ex p.2) (1 : ℤ) := by
  unfold mono Z Zdual
  simp only [Finset.mul_sum, Finset.sum_mul, single_mul_single, one_mul]
  rw [Finset.sum_product, Finset.sum_comm]

theorem count (μ : YoungDiagram) (v : Fin 4 → ℤ) :
    dimT (mono v * Z μ * Zdual μ) =
      (((μ.cells ×ˢ μ.cells).filter fun p => TFixed (v + ex p.1 + -ex p.2)).card : ℤ) := by
  rw [expand]
  change dimTHom _ = _
  rw [map_sum, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  change dimT _ = _
  rw [dimT_single]

theorem fixed_iff (c c' : ℕ × ℕ) : TFixed (0 + ex c + -ex c') ↔ c = c' := by
  obtain ⟨i, j⟩ := c
  obtain ⟨i', j'⟩ := c'
  simp only [TFixed, ex, zero_add, Pi.add_apply, Pi.neg_apply, Prod.mk.injEq]
  simp
  omega

theorem diag (μ : YoungDiagram) : dimT (Z μ * Zdual μ) = (μ.cells.card : ℤ) := by
  have h1 : Z μ * Zdual μ = mono 0 * Z μ * Zdual μ := by
    unfold mono
    rw [← one_def, one_mul]
  rw [h1, count]
  have h2 : ((μ.cells ×ˢ μ.cells).filter fun p => TFixed (0 + ex p.1 + -ex p.2)) = μ.cells.diag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag, fixed_iff]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ h1⟩, h3⟩
  rw [h2, Finset.diag_card]

end P260200984

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_00984_c2.main :=
  ⟨P260200984.count, P260200984.diag⟩
