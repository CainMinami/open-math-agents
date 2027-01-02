import OMAReductions.R_oeis_a006716_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Digit-length bounds: r^2 has between 2m+1 and 2m+2 digits when m = log_10 r.
-/

theorem OMA.solution : OMA.R_oeis_a006716_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro r hr m w
  have hrl := Nat.pow_log_le_self 10 hr.ne'
  have hru := Nat.lt_pow_succ_log_self (by decide : 1 < 10) r
  have lo : 10 ^ (m+m) ≤ r^2 := by
    rw [pow_add, sq]
    exact Nat.mul_le_mul hrl hrl
  have hi : r^2 < 10 ^ ((m+1)+(m+1)) := by
    rw [pow_add, sq]
    exact Nat.mul_self_lt_mul_self hru
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 10) lo
  have hu := Nat.log_lt_of_lt_pow (by positivity : r^2 ≠ 0) hi
  unfold w
  rw [List.length_take, List.length_drop, Nat.length_digits 10 _ (by decide) (by positivity)]
  omega
