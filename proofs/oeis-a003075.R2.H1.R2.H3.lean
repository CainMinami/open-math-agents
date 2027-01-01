import OMAReductions.R_oeis_a003075_R2_H1_R2
import Mathlib

open OMA.S_oeis_a003075

theorem OMA.solution : OMA.R_oeis_a003075_R2_H1_R2.H3 := by
  intro n b A ha k
  induction k with
  | zero => intros; exact Nat.zero_le _
  | succ k ih =>
    intro hk S hS L hL hs
    obtain ⟨⟨x,hx,hbad⟩,hn⟩ := ha k hk S hS
    cases L with
    | nil => exact (hbad (hs x hx)).elim
    | cons c K =>
      obtain ⟨T,hT,ht⟩ := hn c (hL c (by simp))
      rw [List.length_cons]
      apply Nat.succ_le_succ
      apply ih (by omega) T hT K (fun d hd => hL d (List.mem_cons_of_mem _ hd))
      intro y hy
      obtain ⟨z,hz,he⟩ := ht y hy
      rw [he]
      exact hs z hz

