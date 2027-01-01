import OMAReductions.R_oeis_a094405_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a094405_R2_H2_R1.H3 := by
  intro s hs N c H hc h i hi
  have e : s i = c + i*c := by
    induction i, hi using Nat.le_induction with
    | base => exact h
    | succ i hi ih =>
      rw [hs i (by omega), ih, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : c < i), Nat.succ_mul]
      omega
  rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : c < i), zero_add]

