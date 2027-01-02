import OMAReductions.R_oeis_a348320_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a348320

theorem OMA.solution : OMA.R_oeis_a348320_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro m k s len pal
  let l := Nat.digits 10 m
  change l.reverse = l at pal
  change l.length = s+k at len
  have first : Nat.digitsAppend 10 k (m%10^k) = l.take k := by
    have lenk : (l.take k).length = k := by rw [List.length_take,Nat.min_eq_left (by omega)]
    have valid : ∀ x ∈ l.take k, x < 10 := fun x hx =>
      Nat.digits_lt_base (by decide : 1<10) (m := m) (List.mem_of_mem_take hx)
    rw [Nat.self_mod_pow_eq_ofDigits_take k m (by decide)]
    exact (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1<10) k).1 ⟨lenk,valid⟩
  rw [first,Nat.self_div_pow_eq_ofDigits_drop s m (by decide)]
  have e := congrArg List.reverse (List.take_append_drop k l)
  rw [List.reverse_append,pal] at e
  have n : (l.drop k).reverse.length = s := by rw [List.length_reverse,List.length_drop]; omega
  have z : (l.take k).reverse = l.drop s :=
    List.append_inj_right (e.trans (List.take_append_drop s l).symm)
      (by rw [n,List.length_take,Nat.min_eq_left (by omega)])
  rw [z]

