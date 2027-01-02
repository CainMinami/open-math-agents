import OMAReductions.R_oeis_a003327_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Recover both displacements from the integer square root and its residue. -/

open Nat

theorem OMA.solution : OMA.R_oeis_a003327_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro m k d z hm hl hu hw hc
  have hp : 0 < m+k := by omega
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' hl).mp hc.symm
  have he : z = m*d+(m+k)*v := by omega
  refine ⟨v+d,v,?_,?_,rfl,he⟩
  · apply lt_of_mul_lt_mul_left _ hp.le
    calc
      _ = z+k*d := by rw [he]; ring
      _ < _ := hw
  · apply lt_of_mul_lt_mul_left _ hp.le
    omega
