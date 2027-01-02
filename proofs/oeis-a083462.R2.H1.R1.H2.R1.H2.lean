import OMAReductions.R_oeis_a083462_R2_H1_R1_H2_R1
import Mathlib

open OMA.S_oeis_a083462

theorem OMA.solution : OMA.R_oeis_a083462_R2_H1_R1_H2_R1.H2 := by
  intro e o d dl de ho hd hp z
  let q := z/5^d
  let b := o+2^d*(z%5^d)
  have h10 : 10^d = 2^d * 5^d := by rw [← mul_pow]; rfl
  have ob : o < 2^d := lt_of_lt_of_le (by omega : o < 1024)
    (Nat.pow_le_pow_right (by decide : 0 < 2) dl)
  have low : b < 10^d := by
    have h := Nat.mod_lt z (by positivity : 0 < 5^d)
    rw [h10]
    unfold b
    nlinarith [Nat.mul_le_mul_left (2^d) (show z%5^d+1 ≤ 5^d from h)]
  have pack : o+2^e = b+10^d*q := by
    have ze : 2^e = 2^d*z := by unfold z; rw [← pow_add,Nat.add_sub_of_le de]
    rw [ze,h10]
    unfold b q
    linarith only [congrArg (fun a : ℕ => 2^d*a) (Nat.mod_add_div z (5^d))]
  have qp : 0 < q := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero,add_zero] at pack
    have := (Nat.digits_length_le_iff (by decide : 1<10) (o+2^e)).mpr (pack.trans_lt low)
    omega
  let l := Nat.digitsAppend 10 d b
  have size : l.length = d := Nat.length_digitsAppend (by decide : 1<10) d low
  have split : Nat.digits 10 (o+2^e) = l ++ Nat.digits 10 q := by
    have len := (Nat.digits_length_le_iff (by decide : 1<10) _).mpr low
    have h := Nat.digits_append_zeroes_append_digits (k := d-(Nat.digits 10 b).length)
      (n := b) (m := q) (by decide : 1<10) qp
    rw [Nat.add_sub_of_le len] at h
    rw [pack]
    exact h.symm
  unfold isPalindrome at hp
  rw [split,List.reverse_append] at hp
  rw [split,List.length_append] at hd
  have lens : (Nat.digits 10 q).reverse.length = l.length := by rw [List.length_reverse]; omega
  have h := congrArg (Nat.ofDigits 10) (List.append_inj_left hp lens)
  change Nat.ofDigits 10 (Nat.digits 10 q).reverse = b
  simpa only [l,Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits] using h

