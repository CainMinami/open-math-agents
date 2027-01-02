import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a386885 (step)

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x f i
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    rw [Function.iterate_succ_apply', hk]
    let y := step^[k] x
    by_cases h : y % 2 = 0
    · refine ⟨k+1, ?_⟩
      rw [Function.iterate_succ_apply']
      change f y = step y
      simp only [f, step, if_pos h]
    · refine ⟨k+2, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change f y = step (step y)
      have he : (3*y+1)%2=0 := by omega
      simp only [f, step, if_neg h, if_pos he]
