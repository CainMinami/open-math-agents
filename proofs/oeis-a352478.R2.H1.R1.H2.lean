import OMAReductions.R_oeis_a352478_R2_H1_R1
import Mathlib

open Matrix Finset

set_option maxHeartbeats 480000 in
theorem OMA.solution : OMA.R_oeis_a352478_R2_H1_R1.H2 := by
  intro n h e f A fe fr ef symm c Q
  let U : Matrix (Fin h) (Fin n) ℚ := Matrix.of fun i j =>
    (if e i = j then 1 else 0) + (if (e i).rev = j then 1 else 0)
  let V : Matrix (Fin n) (Fin h) ℚ := Matrix.of fun j i =>
    if e i = j then (c (e i))⁻¹ else 0
  have nz (j : Fin n) : c j ≠ 0 := by unfold c; split <;> norm_num
  have cr (j : Fin n) : c j.rev = c j := by simp [c,eq_comm]
  have cv (i : Fin h) (j : Fin n) : U i j = if f j = i then c j else 0 := by
    by_cases b : f j = i
    · subst i
      rw [if_pos rfl]
      rcases ef j with h1|h1
      · simp [U,h1,c]; split <;> norm_num
      · simp [U,h1,c]; split <;> norm_num
    · have l : e i ≠ j := by intro h1; exact b (h1 ▸ fe i)
      have r : (e i).rev ≠ j := by intro h1; exact b (by rw [←h1,fr,fe])
      simp [U,l,r,b]
  have left (B : Matrix (Fin n) (Fin n) ℚ) (i : Fin h) (j : Fin n) :
      (U * B) i j = B (e i) j + B (e i).rev j := by
    simp [Matrix.mul_apply,U,add_mul,ite_mul,Finset.sum_add_distrib]
  have right (B : Matrix (Fin h) (Fin h) ℚ) (i : Fin h) (j : Fin n) :
      (B * U) i j = B i (f j) * c j := by
    simp [Matrix.mul_apply,cv,mul_ite]
  refine ⟨U,V,?_,?_,?_,right⟩
  · ext i j
    simp only [Matrix.mul_apply,V,Matrix.of_apply,mul_ite,mul_zero,
      Finset.sum_ite_eq,mem_univ,if_true,cv,fe,Matrix.one_apply]
    by_cases h1 : i=j
    · subst i; simp [nz]
    · simp [h1,Ne.symm h1]
  · ext i j
    rw [right,left]
    simp only [Q,of_apply]
    rcases ef j with h1|h1
    · rw [h1,div_mul_cancel₀ _ (nz _)]
    · rw [h1,cr,div_mul_cancel₀ _ (nz _),symm,
        show A (e i) j.rev = A (e i).rev j by simpa using symm (e i).rev j,add_comm]
  · intro B i j
    rw [left]
    rcases ef i with h1|h1
    · rw [h1]
    · rw [h1,Fin.rev_rev,add_comm]

