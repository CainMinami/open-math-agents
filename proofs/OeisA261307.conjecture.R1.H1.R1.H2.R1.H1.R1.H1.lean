import OMAReductions.R_OeisA261307_conjecture_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OeisA261307
open OMA.R_OeisA261307_conjecture_R1
open OMA.R_OeisA261307_conjecture_R1_H1_R1
open OMA.R_OeisA261307_conjecture_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro j hj ha hunit
  let factor := fun i : ℕ => (7*(i+a i)+6).minFac
  have hdec := positive_step j hj ha
  rw [hunit] at hdec
  have heq : factor (j+1) = factor j := by
    dsimp only [factor]
    rw [show j+1+a (j+1) = j+a j by omega]
  have hn : a j % factor j ≠ 0 := by
    intro hzero
    have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hzero)
      (Nat.minFac_dvd (7*(j+a j)+6))
    rw [← constant_gcd, hunit] at hd
    exact (Nat.minFac_prime (show 7*(j+a j)+6 ≠ 1 by omega)).not_dvd_one hd
  have hlt := Nat.mod_lt (a j) (show 0 < factor j from Nat.minFac_pos _)
  have hsplit := Nat.mod_add_div (a j) (factor j)
  have hm : a (j+1) = a j % factor j - 1 + factor j * (a j / factor j) := by omega
  change a (j+1) % factor (j+1) + 1 = a j % factor j
  rw [heq, hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : a j % factor j - 1 < factor j)]
  omega
