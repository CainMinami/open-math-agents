import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/157791
-- The upper endpoint lies below every entry in the residue list.
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  exfalso
  refine not_lt_of_ge hi (of_decide_eq_true ((List.all_eq_true (p := fun x : ℕ => decide (602 < x))).mp ?_ n h))
  decide +kernel
