import OMAReductions.R_oeis_a377142_R1_H2_R1_H2_R1
import Mathlib

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a377142_R1_H2_R1_H2_R1.H3 := by
  rintro f mono ⟨M,large⟩
  refine ⟨(M+100)^2,?_⟩
  intro n hn
  let m := n.sqrt+1
  have ml : M+100 ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa only [sq] using hn)
  have mx : 100 ≤ m := by unfold m; omega
  have ns : n < m^2 := by rw [sq]; exact Nat.lt_succ_sqrt n
  have bound := large m (show M ≤ m by unfold m; omega)
  have sqr : m^2 ≤ n+2*m := by unfold m; nlinarith only [Nat.sqrt_le n]
  have quad : 100*m ≤ m^2 := by simpa only [sq] using Nat.mul_le_mul_right m mx
  by_contra! bad
  have x : 58*m^2 ≤ 40*f (m^2) := by linarith only [mono ns.le,bad,sqr,quad]
  have y : 57*m^2+40*(2*m+1) ≤ 40*f (m^2) := by linarith only [quad,x,mx]
  have h := Nat.mul_le_mul_right (40*f (m^2)) y
  have k := Nat.mul_le_mul_left (57*m^2) x
  have p : 0 < m^4 := pow_pos (show 0 < m by omega) _
  linarith only [h,k,bound,p]
