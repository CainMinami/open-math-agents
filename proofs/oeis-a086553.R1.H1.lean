import OMAReductions.R_oeis_a086553_R1
import Mathlib

/-! Proof of oeis-a086553.R1.H1: the only even prime is 2, and a(0) = 1 = 2 - 1. -/

theorem OMA.solution : OMA.R_oeis_a086553_R1.H1 := by
  intro p heven hprime
  have hp2 : p = 2 := by
    rcases hprime.eq_two_or_odd with rfl | hodd
    · rfl
    · omega
  subst hp2
  exact ⟨0, by simp [OMA.S_oeis_a086553.a]⟩
