import OMAStatements.S_arxiv_1909_11247_c2
import Mathlib

namespace OMA.P_arxiv_1909_11247_c2

open Matrix

/-- Explicit form of an element of `SL(2, R)`. -/
lemma sl2_eq {R : Type} [CommRing R] (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    (A : Matrix (Fin 2) (Fin 2) R) = !![A 0 0, A 0 1; A 1 0, A 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma sl2_det {R : Type} [CommRing R] (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

lemma sl2_inv {R : Type} [CommRing R] (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

end OMA.P_arxiv_1909_11247_c2

open Matrix OMA.P_arxiv_1909_11247_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_11247_c2.main := by
  intro R _ A B
  have hA := sl2_det A
  have hB := sl2_det B
  simp only [Matrix.SpecialLinearGroup.coe_mul, sl2_inv]
  rw [sl2_eq A, sl2_eq B]
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  set e := B 0 0
  set f := B 0 1
  set g := B 1 0
  set h := B 1 1
  simp only [Matrix.mul_fin_two, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.head_fin_const]
  constructor
  · ring
  · linear_combination (e ^ 2 + 2 * e * h + h ^ 2 - 2) * hA + (a ^ 2 + 2 * b * c + d ^ 2) * hB
