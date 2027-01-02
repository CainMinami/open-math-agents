import OMAReductions.R_oeis_a006960_R1_H1_R1_H3_R1

/-!
The only admissible `k` is `202`; the 202nd reverse-and-add iterate of `196`
is checked directly by kernel evaluation.
-/

open OMA.S_oeis_a006960

set_option maxRecDepth 100000 in
theorem iter202 : ¬ IsPalindrome (revAdd^[202] 196) := by
  unfold IsPalindrome
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006960_R1_H1_R1_H3_R1.H1 := by
  intro k _ _ hk
  subst hk
  exact iter202
