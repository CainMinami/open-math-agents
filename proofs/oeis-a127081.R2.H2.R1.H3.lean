import OMAReductions.R_oeis_a127081_R2_H2_R1
import Mathlib

open OMA.S_oeis_a127081
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_oeis_a127081_R2_H2_R1.H3 := by
  intro n b forbid
  unfold B
  apply csSup_le'
  rintro k ⟨y,touch,sep⟩
  by_contra! lt
  let f : Fin (b+1) → Fin k := fun i => ⟨i.val,by omega⟩
  let v (i : Fin (b+1)) := y (f i) - c n
  have norm (i) : ‖v i‖ = 2 := by
    rw [show v i = y (f i) - c n from rfl,← dist_eq_norm]
    exact (touch (f i)).2
  apply forbid v norm
  · intro i j ij
    have d := sep (f i) (f j) (fun h => ij (Fin.ext (congrArg (fun z : Fin k => z.val) h)))
    rw [dist_eq_norm,← sub_sub_sub_cancel_right _ _ (c n)] at d
    change 2 ≤ ‖v i - v j‖ at d
    have h := norm_sub_sq_real (v i) (v j)
    rw [norm,norm] at h
    nlinarith
  · refine ⟨c n,?_,?_⟩
    · have h : ‖c n‖ = 1 := by simp [c]
      intro e
      simp [e] at h
    · intro i
      have h := (touch (f i)).1
      rw [show v i = y (f i) - c n from rfl,inner_sub_right,real_inner_self_eq_norm_sq]
      simpa [c,EuclideanSpace.inner_single_left,sub_nonneg] using h

