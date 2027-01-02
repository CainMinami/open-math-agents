import OMAReductions.R_oeis_a339579_R2_H1_R1_H2_R1
import Mathlib

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_oeis_a339579_R2_H1_R1_H2_R1.H3 := by
  intro T F inst S desc
  symm
  apply sum_bij (fun z _ => z.1*z.2+1)
  · rintro ⟨p,q⟩ h
    obtain ⟨_,pr,qr,l,u,lim,f⟩ := mem_filter.mp h
    have low : 2*2 ≤ p*q := Nat.mul_le_mul pr.two_le qr.two_le
    exact (desc _).mpr ⟨by change 4 ≤ p*q+1; omega,lim,f,p,q,pr,qr,l,u,rfl⟩
  · rintro ⟨p,q⟩ hp ⟨r,s⟩ hr e
    obtain ⟨_,pr,qr,l,_,_,_⟩ := mem_filter.mp hp
    obtain ⟨_,rr,sr,k,_,_,_⟩ := mem_filter.mp hr
    have eq : p*q=r*s := Nat.succ.inj e
    have first (a b : ℕ) (pa : a.Prime) (pb : b.Prime) (le : a ≤ b) :
        (a*b).minFac = a := by
      have pos := Nat.mul_le_mul pa.two_le pb.two_le
      have pp := Nat.minFac_prime (show a*b ≠ 1 by omega)
      apply le_antisymm (Nat.minFac_le_of_dvd pa.two_le (dvd_mul_right _ _))
      rcases pp.dvd_mul.mp (Nat.minFac_dvd _) with d|d
      · exact ((pa.eq_one_or_self_of_dvd _ d).resolve_left pp.ne_one).ge
      · exact le.trans ((pb.eq_one_or_self_of_dvd _ d).resolve_left pp.ne_one).ge
    have hpr := (first p q pr qr l).symm.trans
      ((congrArg Nat.minFac eq).trans (first r s rr sr k))
    subst r
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pr.pos eq)
  · intro n hn
    obtain ⟨_,lim,f,p,q,pr,qr,l,u,rfl⟩ := (desc n).mp hn
    have pq : p ≤ p*q := Nat.le_mul_of_pos_right _ qr.pos
    have qq : q ≤ p*q := Nat.le_mul_of_pos_left _ pr.pos
    refine ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨pr.two_le,?_⟩,
      mem_Icc.mpr ⟨qr.two_le,?_⟩⟩,pr,qr,l,u,lim,f⟩,rfl⟩ <;> dsimp <;> omega
  · intro z _
    rfl
