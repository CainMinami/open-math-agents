import OMAReductions.R_oeis_a339579_R2_H1_R1_H2_R1
import Mathlib

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_oeis_a339579_R2_H1_R1_H2_R1.H2 := by
  intro m hm
  constructor
  · rintro ⟨bound,notp⟩
    let p := m.minFac
    let q := m/p
    have pr : p.Prime := Nat.minFac_prime (by omega)
    have eq : m=p*q := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    have l : p ≤ q := by
      apply Nat.le_of_mul_le_mul_left _ pr.pos
      rw [← eq,← sq]
      exact Nat.minFac_sq_le_self (by omega) notp
    have u : q < p^2 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=p)
      rw [← eq,← pow_succ']
      exact bound
    have qp : q.Prime := by
      by_contra bad
      have sub : p ≤ q.minFac := Nat.minFac_le_of_dvd
        (Nat.minFac_prime (show q ≠ 1 by have := pr.two_le; omega)).two_le
        ((Nat.minFac_dvd q).trans (dvd_of_mul_left_eq p eq.symm))
      exact (not_le.mpr u) ((Nat.pow_le_pow_left sub 2).trans
        (Nat.minFac_sq_le_self (pr.pos.trans_le l) bad))
    exact ⟨p,q,pr,qp,l,u,eq⟩
  · rintro ⟨p,q,pr,qr,l,u,rfl⟩
    refine ⟨?_,Nat.not_prime_mul pr.ne_one qr.ne_one⟩
    have pp := Nat.minFac_prime (show p*q ≠ 1 by omega)
    have low : p ≤ (p*q).minFac := by
      rcases pp.dvd_mul.mp (Nat.minFac_dvd _) with d | d
      · exact ((pr.eq_one_or_self_of_dvd _ d).resolve_left pp.ne_one).ge
      · exact l.trans ((qr.eq_one_or_self_of_dvd _ d).resolve_left pp.ne_one).ge
    exact lt_of_lt_of_le (show p*q<p^3 by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left u pr.pos)
      (Nat.pow_le_pow_left low 3)
