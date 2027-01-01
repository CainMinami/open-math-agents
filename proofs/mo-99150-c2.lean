import OMAStatements.S_mo_99150_c2
import Mathlib

namespace CuspW3b

open Polynomial

/-- Polynomials with vanishing linear coefficient. -/
def noLin : Subalgebra ℚ ℚ[X] where
  carrier := {p | p.coeff 1 = 0}
  mul_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at *
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [hp, hq]
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at *
    rw [coeff_add, hp, hq, add_zero]
  algebraMap_mem' := by
    intro r
    simp

theorem adjoin_le : Algebra.adjoin ℚ ({X ^ 2, X ^ 3} : Set ℚ[X]) ≤ noLin := by
  rw [Algebra.adjoin_le_iff]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl <;> simp [noLin, coeff_X_pow]

theorem X_not_mem : (X : ℚ[X]) ∉ Algebra.adjoin ℚ ({X ^ 2, X ^ 3} : Set ℚ[X]) := by
  intro h
  have := adjoin_le h
  simp [noLin] at this

noncomputable abbrev B := Algebra.adjoin ℚ ({X ^ 2, X ^ 3} : Set ℚ[X])

theorem not_closed : ¬ IsIntegrallyClosed B := by
  intro hic
  let x2 : B := ⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩
  let x3 : B := ⟨X ^ 3, Algebra.subset_adjoin (by simp)⟩
  have hx2 : x2 ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp [x2] at this
  let K := FractionRing B
  have inj := IsFractionRing.injective B K
  have h2 : algebraMap B K x2 ≠ 0 := by
    intro h; apply hx2; apply inj; rw [h, map_zero]
  let y : K := algebraMap B K x3 / algebraMap B K x2
  have rel : x3 * x3 = x2 * x2 * x2 := by
    apply Subtype.ext
    simp only [x2, x3, MulMemClass.coe_mul]
    ring
  have hy : y ^ 2 = algebraMap B K x2 := by
    simp only [y, div_pow]
    rw [div_eq_iff (pow_ne_zero 2 h2), pow_two, pow_two, ← map_mul, ← map_mul, ← map_mul, rel, mul_assoc]
  have hint : IsIntegral B y := by
    refine ⟨X ^ 2 - C x2, ?_, ?_⟩
    · exact monic_X_pow_sub_C x2 (by norm_num)
    · simp [eval₂_sub, hy]
  obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff K).mp hic hint
  have hb2 : b * x2 = x3 := by
    apply inj
    rw [map_mul, hb]
    exact div_mul_cancel₀ _ h2
  have hbX : (b : ℚ[X]) * X ^ 2 = X * X ^ 2 := by
    have := congrArg Subtype.val hb2
    simp only [x2, x3, MulMemClass.coe_mul] at this
    rw [this]; ring
  have : (b : ℚ[X]) = X := mul_right_cancel₀ (pow_ne_zero 2 X_ne_zero) hbX
  have hb' := b.2
  rw [this] at hb'
  exact X_not_mem hb'

end CuspW3b

theorem OMA.solution : type_of% @OMA.S_mo_99150_c2.main := by
  refine ⟨CuspW3b.X_not_mem, ⟨fun e => ?_⟩⟩
  apply CuspW3b.not_closed
  exact IsIntegrallyClosed.of_equiv e.toRingEquiv.symm
