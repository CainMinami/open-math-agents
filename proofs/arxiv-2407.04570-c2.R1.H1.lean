import OMAReductions.R_arxiv_2407_04570_c2_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2407_04570_c2_R1.H1 := by
  unfold OMA.R_arxiv_2407_04570_c2_R1.H1
  intro p n d heven hp hn hd hbound hmod hhalf hex
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact (hmod (by change d % 1 = 0; exact Nat.mod_one d)).elim
  · omega
