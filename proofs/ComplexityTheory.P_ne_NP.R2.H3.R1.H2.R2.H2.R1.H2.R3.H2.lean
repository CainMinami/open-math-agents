import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R1.H2.R3.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R1.H2.R3
-- Credit: @Zauberio

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R3.H2 := by
  intro init step k n r h32 hbound
  dsimp only
  constructor
  · intro t ht
    have hlen : (List.replicate (31 * 2 ^ r) false ++ t).length ≤ 2 ^ n := by
      simp only [List.length_append, List.length_replicate]; omega
    have hb := hbound (List.replicate (31 * 2 ^ r) false ++ t) hlen
    simpa only [List.foldl_append] using hb
  · intro x y hxy
    simp only [List.foldl_append, hxy]
