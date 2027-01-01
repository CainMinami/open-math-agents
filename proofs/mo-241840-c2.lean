import OMAStatements.S_mo_241840_c2
import Mathlib

open OMA.S_mo_241840_c2 Matrix

namespace EuclidSL2

variable {R : Type} [EuclideanDomain R]

private lemma upper_coe (a : R) :
    ((upper a : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl

private lemma lower_coe (a : R) :
    ((lower a : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl

private noncomputable def w : SpecialLinearGroup (Fin 2) R := upper (-1) * lower 1 * upper (-1)

private lemma w_coe : ((w : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [w, upper_coe, lower_coe, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma upper_neg (q : R) : upper q * upper (-q) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper_coe, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ext2 {A B : SpecialLinearGroup (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

end EuclidSL2

open EuclidSL2 in
theorem OMA.solution : type_of% @OMA.S_mo_241840_c2.main := by
  intro R _
  set H := Subgroup.closure (Set.range (upper (R := R)) ∪ Set.range (lower (R := R))) with hH
  have hu : ∀ a : R, upper a ∈ H := fun a => Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)
  have hl : ∀ a : R, lower a ∈ H := fun a => Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)
  have hw : (w : SpecialLinearGroup (Fin 2) R) ∈ H := H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  have hdet : ∀ A : SpecialLinearGroup (Fin 2) R, A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := fun A => by
    have := A.2; rw [Matrix.det_fin_two] at this; exact this
  -- triangular case
  have tri : ∀ A : SpecialLinearGroup (Fin 2) R, A 1 0 = 0 → A ∈ H := by
    intro A h0
    have ha : A 0 0 * A 1 1 = 1 := by have := hdet A; rw [h0, mul_zero, sub_zero] at this; exact this
    have ha' : A 1 1 * A 0 0 = 1 := by rw [mul_comm]; exact ha
    have e : A = upper (A 0 0) * lower (-A 1 1) * upper (A 0 0) * w * upper (A 1 1 * A 0 1) := by
      apply ext2 <;>
        simp [upper_coe, lower_coe, SpecialLinearGroup.coe_mul, w_coe, Matrix.mul_apply, Fin.sum_univ_two, h0,
          ha, ha'] <;>
        first
          | done
          | linear_combination (-(A 0 1)) * ha
          | linear_combination (A 0 1) * ha
    rw [e]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)) hw) (hu _)
  rw [eq_top_iff]
  intro A _
  suffices key : ∀ c : R, ∀ A : SpecialLinearGroup (Fin 2) R, A 1 0 = c → A ∈ H from key _ A rfl
  intro c
  refine WellFounded.induction (C := fun c => ∀ A : SpecialLinearGroup (Fin 2) R, A 1 0 = c → A ∈ H)
    (@EuclideanDomain.r_wellFounded R _) c ?_
  intro c ih A hc
  by_cases hc0 : c = 0
  · exact tri A (hc ▸ hc0)
  set q := A 0 0 / c
  set C := w * upper (-q) * A with hC
  have hC10 : C 1 0 = A 0 0 % c := by
    have hd : c * q + A 0 0 % c = A 0 0 := EuclideanDomain.div_add_mod _ _
    simp [hC, SpecialLinearGroup.coe_mul, w_coe, upper_coe, Matrix.mul_apply, Fin.sum_univ_two, hc]
    linear_combination (-1 : R) * hd
  have hCH : C ∈ H := ih _ (EuclideanDomain.mod_lt _ hc0) C hC10
  have e : A = upper q * w⁻¹ * C := by
    rw [hC, mul_assoc, mul_assoc, inv_mul_cancel_left, ← mul_assoc, upper_neg, one_mul]
  rw [e]
  exact H.mul_mem (H.mul_mem (hu _) (H.inv_mem hw)) hCH
