import OMAReductions.R_oeis_a276511_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a276511

theorem OMA.solution : OMA.R_oeis_a276511_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro i j hij hp
  induction j, hij using Nat.le_induction with
  | base => exact hp
  | succ j _ ih =>
    rw [catalanMersenne] at hp
    exact ih (Nat.Prime.of_mersenne (p := catalanMersenne j) hp)
