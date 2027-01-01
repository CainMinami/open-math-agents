import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Matching outer decimal blocks and the parity test. The exclusion of multiples of ten comes from worker p. -/


namespace A339624Zero
open OMA.S_oeis_a339624

theorem not_pal_of_ten_dvd {m : ℕ} (hm : 0 < m) (h : 10 ∣ m) : ¬ Pal m := by
  intro hp
  obtain ⟨q, rfl⟩ := h
  have hq : 0 < q := by omega
  have hd : Nat.digits 10 (10 * q) = 0 :: Nat.digits 10 q := by
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_div_cancel_left q (by norm_num : 0 < 10)]
  have hne : Nat.digits 10 (10 * q) ≠ [] := by rw [hd]; simp
  have hlast := Nat.getLast_digit_ne_zero 10 (show 10 * q ≠ 0 by omega)
  apply hlast
  have h1 : (Nat.digits 10 (10 * q)).reverse.head? = some 0 := by rw [hp, hd]; rfl
  rw [List.head?_reverse, List.getLast?_eq_some_getLast hne] at h1
  exact Option.some_injective _ h1

end A339624Zero

namespace OMA.P_A339624_reflect

lemma mirror (m t : ℕ) (hm : (Nat.digits 10 m).reverse = Nat.digits 10 m)
    (ht : t ≤ (Nat.digits 10 m).length) :
    m / 10^((Nat.digits 10 m).length-t) =
      Nat.ofDigits 10 (Nat.digitsAppend 10 t (m%10^t)).reverse := by
  have hl : ((Nat.digits 10 m).take t).length = t := by
    rw [List.length_take, min_eq_left ht]
  have he : Nat.digitsAppend 10 t (Nat.ofDigits 10 ((Nat.digits 10 m).take t)) =
      (Nat.digits 10 m).take t := by
    apply (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 10) t).1
    exact ⟨hl,fun _ h => Nat.digits_lt_base (by decide) (List.mem_of_mem_take h)⟩
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide),
    Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide),he,List.reverse_take,hm]

lemma even_pal (m : ℕ) (hm : (Nat.digits 10 m).reverse = Nat.digits 10 m)
    (ht : Even (Nat.digits 10 m).length) : 11 ∣ m :=
  Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hm) ht

end OMA.P_A339624_reflect

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m hm hp
  exact ⟨fun h => A339624Zero.not_pal_of_ten_dvd hm h hp,
    OMA.P_A339624_reflect.even_pal m hp,fun t => OMA.P_A339624_reflect.mirror m t hp⟩

