import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Source: https://oeis.org/A002450
-- Credit: @Dugongue (statement)
-- The upper endpoint lies below every entry in the residue list.
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 16384)] at h
  exfalso
  refine not_lt_of_ge hi (of_decide_eq_true ((List.all_eq_true (p := fun x : ℕ => decide (301 < x))).mp ?_ n h))
  decide +kernel
