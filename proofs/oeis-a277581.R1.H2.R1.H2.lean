import OMAReductions.R_oeis_a277581_R1_H2_R1
import Mathlib

open Finset Polynomial

theorem OMA.solution : OMA.R_oeis_a277581_R1_H2_R1.H2 := by
  intro n k c p q i j hn hk hi hj hp hq
  rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hn)]
  have hg : max p q - min p q ≤ (2*c+2)*k := by omega
  have h : (max p q - min p q)^2 ≤ (2*c+2)^2 * n :=
    calc
      _ ≤ ((2*c+2)*k)^2 := Nat.pow_le_pow_left hg 2
      _ = (2*c+2)^2 * k^2 := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hk
  exact_mod_cast h

