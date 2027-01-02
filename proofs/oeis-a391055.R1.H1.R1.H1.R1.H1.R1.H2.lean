import OMAReductions.R_oeis_a391055_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! A two-adic estimate for the visits to a growth class.

At a transition with 2q = 3p+1 the excess of the valuation of p+1
over two drops by exactly the indicator of p = 7 mod 8. All other
steps contribute only the excess at their destination to our upper
bound. H4 tests one product over these other steps.
-/

open OMA.S_oeis_a391055 Finset

set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_oeis_a391055_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V u P inst h0 hs j
  rw [card_filter]
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    rw [sum_range_succ,sum_range_succ]
    have := hs j
    omega
