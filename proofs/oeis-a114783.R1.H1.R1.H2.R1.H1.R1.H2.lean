import OMAReductions.R_oeis_a114783_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Change coordinates to divide the norm by negative nine and sharpen the bounding box. -/

open Int

theorem OMA.solution : OMA.R_oeis_a114783_R1_H1_R1_H2_R1_H1_R1.H2 := by
  rintro q s t c hs ht hn ⟨u,hu⟩
  subst s
  refine ⟨u,t-u,by ring,by ring,?_,?_,?_⟩
  · nlinarith only [hs,ht,sq_nonneg (4*t+9*u),sq_nonneg t]
  · nlinarith only [hs,ht,sq_nonneg (13*t+27*u),sq_nonneg t]
  · linarith only [hn]
