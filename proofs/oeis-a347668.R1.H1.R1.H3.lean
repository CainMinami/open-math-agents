import OMAReductions.R_oeis_a347668_R1_H1_R1
import Mathlib

open OMA.S_oeis_a347668 OMA.R_oeis_a347668_R1 OMA.R_oeis_a347668_R1_H1_R1 Function

theorem OMA.solution : OMA.R_oeis_a347668_R1_H1_R1.H3 := by
  intro m e pos high term
  constructor
  · obtain ⟨j,hj⟩ := term
    induction j generalizing m with
    | zero =>
      change m = 1 at hj
      subst m
      have h := power_height 0
      change L 1 = 0 at h
      omega
    | succ j ih =>
      have iffH := next_iff m e pos (by omega) ⟨j+1,hj⟩ (fun _ => high)
      rw [iterate_succ_apply] at hj
      intro h
      rcases iffH.mp h with dv | tail
      · exact ⟨0,dv⟩
      obtain ⟨i,hi⟩ := ih _ (positive_next pos) hj tail
      exact ⟨i+1,by rwa [iterate_succ_apply]⟩
  · rintro ⟨i,hi⟩
    induction i generalizing m with
    | zero =>
      exact (next_iff m e pos (by omega) term (fun _ => high)).mpr (Or.inl hi)
    | succ i ih =>
      rw [iterate_succ_apply] at hi
      exact (next_iff m e pos (by omega) term (fun _ => high)).mpr
        (Or.inr (ih _ (positive_next pos) (term_next term) hi))
