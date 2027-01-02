import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- Every permitted remainder in the list is at least 9936, which exceeds the upper bound 2464. -/

theorem OMA.solution :
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hhi hmem
  have lower {l : List ℕ} (hm : n % 39366 ∈ l)
      (hb : l.all (fun x => decide (9936 ≤ x)) = true) : 9936 ≤ n % 39366 :=
    of_decide_eq_true (List.all_eq_true.mp hb _ hm)
  exact (not_le_of_gt (show 2464 < 9936 by decide)
    ((lower hmem (by decide +kernel)).trans ((Nat.mod_le _ _).trans hhi))).elim
