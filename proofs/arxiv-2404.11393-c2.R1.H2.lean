import OMAReductions.R_arxiv_2404_11393_c2_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2404_11393_c2_R1.H2 := by
  unfold OMA.R_arxiv_2404_11393_c2_R1.H2
  intro B _ M S hB hS
  haveI : IsEmpty B := not_nonempty_iff.mp hB
  exact False.elim (hS (Set.eq_univ_of_forall fun x => IsEmpty.elim inferInstance x))
