import OMAReductions.R_oeis_a237123_R1_H1_R1
import Mathlib

open Finset Polynomial

theorem OMA.solution : OMA.R_oeis_a237123_R1_H1_R1.H1 := by
  intro a k ha
  have ident := Nat.totient_mul_prod_primeFactors a
  constructor
  · rintro ⟨t,ht⟩
    let P := ∏ p ∈ a.primeFactors, p
    have hp : 0 < P := prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos
    let m := a/P
    have hm : m * P = a := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd a)
    refine ⟨a.primeFactors,m,t,fun _ h => Nat.prime_of_mem_primeFactors h,?_,hm.symm,?_⟩
    · intro p h
      obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
      exact Nat.mem_primeFactors.mpr ⟨pr,hd.trans ⟨P,hm.symm⟩,ha.ne'⟩
    · apply Nat.mul_right_cancel hp
      rw [← ht]
      calc
        _ = m * P * (∏ p ∈ a.primeFactors, (p-1)) := by ring
        _ = _ := by rw [hm]; exact ident.symm
  · rintro ⟨S,m,t,pr,sub,eq,power⟩
    have hP : 0 < ∏ p ∈ S, p := prod_pos fun p h => (pr p h).pos
    have hm : m ≠ 0 := by intro hz; rw [hz,zero_mul] at eq; omega
    have supp : a.primeFactors = S := by
      rw [eq,Nat.primeFactors_mul hm hP.ne',Nat.primeFactors_prod pr]
      ext p
      simp only [mem_union]
      exact ⟨fun h => h.elim (@sub p) id, Or.inr⟩
    rw [supp,eq] at ident
    refine ⟨t,Nat.mul_right_cancel hP ?_⟩
    rw [eq,ident,← power]
    ring
