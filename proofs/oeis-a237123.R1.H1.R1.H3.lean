import OMAReductions.R_oeis_a237123_R1_H1_R1
import Mathlib

open Finset Polynomial

theorem OMA.solution : OMA.R_oeis_a237123_R1_H1_R1.H3 := by
  intro T k h
  refine ⟨T.orderEmbOfFin h,(T.orderEmbOfFin h).strictMono,T.orderEmbOfFin_mem h,?_⟩
  have e := sum_image (s := univ) (f := fun a : ℕ => a) (T.orderEmbOfFin h).injective.injOn
  rw [T.image_orderEmbOfFin_univ h] at e
  exact e.symm
