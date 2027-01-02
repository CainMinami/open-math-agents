import OMAReductions.R_oeis_a088503_R1_H1_R1
import Mathlib

/-! A nontrivial cube root exists precisely when three divides the order of the unit group. -/
open Finset OMA.R_oeis_a088503_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a088503_R1_H1_R1.H2 := by
  intro p hp
  by_cases h3 : p = 3
  · subst p
    decide +kernel
  let : Fact p.Prime := ⟨hp⟩
  rw [root_card, if_neg h3]
  by_cases h : p%3 = 1
  · rw [if_pos h]
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      omega
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hd
    let z : ZMod p := u
    have hz : z ≠ 1 := by
      intro he
      have he' : u = 1 := Units.ext he
      rw [he', orderOf_one] at hu
      omega
    have h0 : z ≠ 0 := u.ne_zero
    have hp3 : z^3 = 1 := by
      have hc : u^3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hu])
      exact (Units.val_pow_eq_pow_val u 3).symm.trans (congrArg Units.val hc)
    have root : z^2+z+1=0 := by
      have he : (z-1)*(z^2+z+1) = 0 := by
        linear_combination hp3
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz)
    have hne : z ≠ z^2 := by
      intro he
      apply hz
      apply mul_left_cancel₀ h0
      rw [mul_one, ← sq]
      exact he.symm
    have hs : (univ.filter (fun x : ZMod p => x^2+x+1 = 0)) = {z,z^2} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      have eq : x^2+x+1 = (x-z)*(x-z^2) := by
        linear_combination x * root - hp3
      rw [eq, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    rw [hs,card_pair hne]
  · rw [if_neg h, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro z hz
    have he := (mem_filter.mp hz).2
    have hz3 : z^3 = 1 := by linear_combination (z-1)*he
    have hne : z ≠ 0 := by
      intro e
      simp [e] at hz3
    have hc : Nat.Coprime 3 (p-1) :=
      (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by have := hp.two_le; omega)
    have hpow := pow_gcd_eq_one.mpr ⟨hz3,ZMod.pow_card_sub_one_eq_one hne⟩
    rw [hc.gcd_eq_one,pow_one] at hpow
    rw [hpow] at he
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by
      norm_num at he ⊢
      exact he)
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
