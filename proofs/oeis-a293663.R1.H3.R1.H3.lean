import OMAReductions.R_oeis_a293663_R1_H3_R1
import Mathlib

open OMA.S_oeis_a293663

theorem OMA.solution : OMA.R_oeis_a293663_R1_H3_R1.H3 := by
  intro w j p hn hj hp hc hlt hd hprime
  have split : Nat.ofDigits 10 w = Nat.ofDigits 10 (w.take j) +
      10^j * Nat.ofDigits 10 (w.drop j) := by
    have e := Nat.ofDigits_append (b := 10) (l1 := w.take j) (l2 := w.drop j)
    rwa [List.take_append_drop, List.length_take, min_eq_left hj.le] at e
  have he : Nat.ofDigits 10 w + (10^w.length - 1) * Nat.ofDigits 10 (w.take j) =
      10^j * Nat.ofDigits 10 (w.rotate j) := by
    rw [split, List.rotate_eq_drop_append_take hj.le, Nat.ofDigits_append,
      List.length_drop, mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le]
    have heq := Nat.sub_add_cancel (show 1 ≤ 10^w.length from Nat.one_le_pow _ _ (by decide))
    nlinarith only [congrArg (fun x : ℕ => x * Nat.ofDigits 10 (w.take j)) heq]
  rw [he] at hd
  have hdiv := (hc.pow_right j).dvd_of_dvd_mul_left hd
  have hne : w.rotate j ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp only [List.length_rotate, List.length_nil] at hh
    omega
  have hlast := hn _ (List.mem_rotate.mp (List.getLast_mem hne))
  have bound := Nat.pow_length_le_mul_ofDigits (b := 8) hne hlast
  rw [List.length_rotate] at bound
  change 10^w.length ≤ 10 * Nat.ofDigits 10 (w.rotate j) at bound
  rcases (Nat.dvd_prime hprime).mp hdiv with h | h <;> omega
