import OMAReductions.R_oeis_a352478_R2_H2_R1
import Mathlib

open Matrix Finset

set_option maxHeartbeats 450000 in
theorem OMA.solution : OMA.R_oeis_a352478_R2_H2_R1.H2 := by
  intro n h e A inj sep covers symm Q
  let U : Matrix (Fin h) (Fin n) ℚ := Matrix.of fun i j =>
    (if e i = j then 1 else 0) - (if (e i).rev = j then 1 else 0)
  have left {m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ) (i : Fin h) (j : Fin m) :
      (U * B) i j = B (e i) j - B (e i).rev j := by
    simp [Matrix.mul_apply,U,sub_mul,ite_mul,Finset.sum_sub_distrib]
  have plus (i k : Fin h) : U i (e k) = if i=k then 1 else 0 := by
    have ne := (sep k i).symm
    simp [U,ne,inj.eq_iff]
  have minus (i k : Fin h) : U i (e k).rev = -(if i=k then 1 else 0) := by
    have rev : (e i).rev = (e k).rev ↔ i = k :=
      ⟨fun r => inj (by simpa using congrArg Fin.rev r),by rintro rfl; rfl⟩
    simp [U,sep,rev]
  have fixed (i : Fin h) (j : Fin n) (r : j.rev=j) : U i j = 0 := by
    have eq : (e i).rev = j ↔ e i = j := by
      constructor
      · intro h1
        simpa [r] using congrArg Fin.rev h1
      · intro h1
        rw [h1,r]
    simp [U,eq]
  refine ⟨U,?_,?_,?_⟩
  · ext i j
    rw [left,transpose_apply,transpose_apply,plus,minus,Matrix.smul_apply,smul_eq_mul,one_apply]
    by_cases r : i=j
    · subst j; norm_num
    · simp [r,Ne.symm r]
  · ext i j
    rw [left,Matrix.mul_apply]
    rcases covers j with ⟨k,rfl⟩|⟨k,rfl⟩|r
    · simp [plus,mul_ite,Q]
    · have flip : A (e i) (e k).rev = A (e i).rev (e k) := by
        simpa using symm (e i).rev (e k)
      simp only [minus,mul_neg,mul_ite,mul_one,mul_zero,sum_neg_distrib,
        sum_ite_eq',mem_univ,if_true,Q,of_apply,flip,symm,neg_sub]
    · have eq := symm (e i) j
      rw [r] at eq
      simp [fun k => fixed k j r,eq]
  · intro B i j
    rw [Matrix.mul_apply]
    rcases covers i with ⟨k,rfl⟩|⟨k,rfl⟩|r
    · simp [transpose_apply,plus,ite_mul,left]
    · simp [transpose_apply,minus,neg_mul,ite_mul,left,Finset.sum_neg_distrib]
    · simp [fun k => fixed k i r,r]

