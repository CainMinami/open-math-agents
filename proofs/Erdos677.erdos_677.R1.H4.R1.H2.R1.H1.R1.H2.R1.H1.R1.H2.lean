import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro m n hlo hhi hmn _ heq
  have nodup : ((List.range 196).map fun i => Finset.lcmInterval (i + 105) 6).Nodup := by
    decide +kernel
  have small : ∀ n < 105, Finset.lcmInterval n 6 < 127159524960 := by decide +kernel
  have big : ∀ i < 150, 127159524960 ≤ Finset.lcmInterval (i + 151) 6 := by decide +kernel
  by_cases hn : n < 105
  · have := small n hn
    have := big (m - 151) (by omega)
    rw [show m - 151 + 151 = m by omega] at this
    omega
  · have := (List.nodup_map_iff_inj_on List.nodup_range).mp nodup (m - 105)
      (List.mem_range.mpr (by omega)) (n - 105) (List.mem_range.mpr (by omega))
      (by rwa [show m - 105 + 105 = m by omega, show n - 105 + 105 = n by omega])
    omega
