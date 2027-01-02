import OMAReductions.R_oeis_a047704_R1_H2_R1_H1_R1
import Mathlib

/-! The two non-even slots are filled by symmetric offsets from 4c. -/

theorem OMA.solution : OMA.R_oeis_a047704_R1_H2_R1_H1_R1.H2 := by
  intro c t x y ht
  let A := 4*c+t
  let B := 4*c-t
  have ha : 0 < A := by unfold A; omega
  have hb : 0 < B := by unfold B; omega
  have he : 8 * (x^3 + y^3 + 16*c^3 + 3*c*t^2) =
      (2*x)^3 + (2*y)^3 + A^3 + B^3 := by
    unfold A B
    zify [ht.le]
    ring
  rw [he]
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      refine ⟨2,by decide,by decide,![A,B],?_,?_⟩
      · intro i
        fin_cases i <;> simp <;> omega
      · simp [Fin.sum_univ_succ]
    · refine ⟨3,by decide,by decide,![2*y,A,B],?_,?_⟩
      · intro i
        fin_cases i <;> simp <;> omega
      · simp [Fin.sum_univ_succ, add_assoc]
  · by_cases hy : y = 0
    · subst y
      refine ⟨3,by decide,by decide,![2*x,A,B],?_,?_⟩
      · intro i
        fin_cases i <;> simp <;> omega
      · simp [Fin.sum_univ_succ, add_assoc]
    · refine ⟨4,by decide,by decide,![2*x,2*y,A,B],?_,?_⟩
      · intro i
        fin_cases i <;> simp <;> omega
      · simp [Fin.sum_univ_succ, add_assoc]
