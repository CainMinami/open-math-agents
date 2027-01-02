import OMAReductions.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Identify the obstructing odd primes via the multiplicative order. -/

open Finset

theorem OMA.solution : OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp hp2 g hg
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨hp2⟩
  have ho := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hg)
  have hd := Nat.div_dvd_of_dvd ho
  have hpos : 0 < (p-1)/orderOf g := Nat.div_pos (Nat.le_of_dvd (by omega) ho)
    (by
      by_contra! h
      rw [show orderOf g = 0 by omega, zero_dvd_iff] at ho
      omega)
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2.ne')
  have htwo : 2 ∣ p-1 := by omega
  ext q
  rw [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨hne,hq⟩,he⟩
    have hpr := (Nat.mem_primeFactors.mp hq).1
    have hqd := (Nat.mem_primeFactors.mp hq).2.1
    have hqo := hpr.odd_of_ne_two hne
    have ht := hqo.coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hqd
    have hgq : g^((p-1)/2) = -1 := by
      have hdiv : q ∣ (p-1)/2 := Nat.dvd_div_of_mul_dvd ht
      rw [← Nat.div_mul_cancel hdiv, Nat.div_div_eq_div_mul, pow_mul, he, hqo.neg_one_pow]
    have heq : g^((p-1)/q) = 1 := by
      have hdiv : 2 ∣ (p-1)/q := Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
      rw [← Nat.div_mul_cancel hdiv, Nat.div_div_eq_div_mul, mul_comm q 2, pow_mul,
        he, neg_sq, one_pow]
    rw [if_pos hgq]
    refine Nat.mem_primeFactors.mpr ⟨hpr,?_,hpos.ne'⟩
    rw [Nat.dvd_div_iff_mul_dvd ho, mul_comm, ← Nat.dvd_div_iff_mul_dvd hqd]
    exact orderOf_dvd_of_pow_eq_one heq
  · split_ifs with hs
    · intro h
      obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp h
      have hqd := hdiv.trans hd
      have heq : g^((p-1)/q) = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd hqd, mul_comm,
          ← Nat.dvd_div_iff_mul_dvd ho]
        exact hdiv
      have hne : q ≠ 2 := by
        rintro rfl
        exact ZMod.neg_one_ne_one (hs.symm.trans heq)
      refine ⟨⟨hne,Nat.mem_primeFactors.mpr ⟨hpr,hqd,by omega⟩⟩,?_⟩
      have ht := (hpr.odd_of_ne_two hne).coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hqd
      have htq : 2 ∣ (p-1)/q := Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
      rw [← Nat.div_mul_cancel htq, Nat.div_div_eq_div_mul, mul_comm q 2, pow_mul] at heq
      apply (sq_eq_one_iff.mp heq).resolve_left
      intro he
      have ht2 : q ∣ (p-1)/2 := Nat.dvd_div_of_mul_dvd ht
      rw [← Nat.div_mul_cancel ht2, Nat.div_div_eq_div_mul, pow_mul, he, one_pow] at hs
      exact ZMod.neg_one_ne_one hs.symm
    · simp
