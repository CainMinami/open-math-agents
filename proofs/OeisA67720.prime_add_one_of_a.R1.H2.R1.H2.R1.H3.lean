import OMAReductions.R_OeisA67720_prime_add_one_of_a_R1_H2_R1_H2_R1
import Mathlib

/-! A067720. Repeated factors and bounds for the cofactor of the successor. -/

namespace TotientBridgeB

-- The prime factor estimate is from the first reduction of A067720 by @LDJAI.
private theorem prime_factor_bound {p n : ℕ} (hp : p.Prime) (hn : p ∣ n) :
    p * n.totient ≤ (p - 1) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, rfl⟩ := hn
    by_cases hm : m = 0
    · simp [hm]
    by_cases hd : p ∣ m
    · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      have hmp : 0 < m := Nat.pos_of_ne_zero hm
      have hlt : m < p * m := by nlinarith [Nat.mul_le_mul_right m hp.two_le]
      have h := Nat.mul_le_mul_left p (ih m hlt hd)
      nlinarith
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      have h := Nat.mul_le_mul_left (p * (p - 1)) m.totient_le
      nlinarith

lemma cofactor {k p q d : ℕ} (hk : 1 < k) (he : (k^2+1).totient = k*(k+1).totient)
    (hq : q.Prime) (hd : q ∣ k^2+1) (hp : p.Prime) (e : k+1 = p*d)
    (hl : 2*q+1 ≤ p) : d < 2*q*(d-d.totient) := by
  have hb := prime_factor_bound hq hd
  rw [he] at hb
  have q2 := hq.two_le
  have lt : q*(k+1).totient < (q-1)*(k+1) := by
    suffices h : k * (q*(k+1).totient) < k * ((q-1)*(k+1)) from Nat.lt_of_mul_lt_mul_left h
    nlinarith only [hb, Nat.mul_lt_mul_of_pos_left (show k^2+1 < k*(k+1) by nlinarith)
      (by omega : 0 < q-1)]
  have lo : (p-1)*d.totient ≤ (k+1).totient := by
    rw [e]
    by_cases h : p ∣ d
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
  have h := lt_of_le_of_lt (Nat.mul_le_mul_left q lo) lt
  rw [e] at h
  have h1 : (p-1)+1 = p := by omega
  have h2 : (q-1)+1 = q := by omega
  have gap : q*p*d.totient + p*d < q*p*d + q*d.totient := by
    nlinarith only [h,congrArg (fun x : ℕ => q*x*d.totient) h1,
      congrArg (fun x : ℕ => x*p*d) h2]
  have loss : d-d.totient+d.totient = d := Nat.sub_add_cancel d.totient_le
  have pd : p*d < p*(2*q*(d-d.totient)) := by
    nlinarith only [gap,congrArg (fun x : ℕ => q*p*x) loss,
      Nat.mul_le_mul_right d (show 2*q ≤ p by omega),
      Nat.mul_le_mul_left (2*q) d.totient_le]
  exact Nat.lt_of_mul_lt_mul_left pd

lemma transfer {k q : ℕ} (he : (k^2+1).totient = k*(k+1).totient)
    (hq : q.Prime) (hd : q^2 ∣ k^2+1) : q ∣ (k+1).totient := by
  obtain ⟨d,hd⟩ := hd
  rw [sq q,mul_assoc] at hd
  have hh : q ∣ (k^2+1).totient := by
    rw [hd,Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q d)]
    exact dvd_mul_right _ _
  rw [he] at hh
  apply (hq.dvd_mul.mp hh).resolve_left
  intro hn
  apply hq.not_dvd_one
  exact (Nat.dvd_add_iff_right (dvd_pow hn (by decide : 2 ≠ 0))).mpr
    (hd.symm ▸ dvd_mul_right q (q*d))

theorem repeated : OMA.R_OeisA67720_prime_add_one_of_a_R1_H2_R1_H2_R1.H3 := by
  intro k he eq q hq hsq
  have div : q ∣ k^2+1 := dvd_trans (dvd_pow (dvd_refl _) (by decide : 2 ≠ 0)) hsq
  have km : k % 2 = 0 := Nat.even_iff.mp he
  have nq : q ≠ 2 := by
    intro e
    rw [e,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,sq,Nat.mul_mod,km] at div
    norm_num at div
  have q2 := hq.two_le
  have miss : ¬q ∣ k+1 := by
    intro dh
    have dr : q ∣ (k+1)^2+2 := by
      rw [show (k+1)^2+2=k^2+1+2*(k+1) by ring]
      exact dvd_add div (dvd_mul_of_dvd_right dh _)
    have dq := (Nat.dvd_add_iff_right (dvd_pow dh (by decide : 2 ≠ 0))).mpr dr
    have := Nat.le_of_dvd (by decide) dq
    omega
  have mul := dvd_mul_of_dvd_left (transfer eq hq hsq) (∏ p ∈ (k+1).primeFactors, p)
  rw [Nat.totient_mul_prod_primeFactors] at mul
  obtain ⟨p,mem,dp⟩ := (hq.prime.dvd_finsetProd_iff _).mp ((hq.dvd_mul.mp mul).resolve_left miss)
  have hp := Nat.prime_of_mem_primeFactors mem
  obtain ⟨d,ed⟩ := Nat.dvd_of_mem_primeFactors mem
  have pp := hp.two_le
  have pd : 0 < d := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ed
  have odd : p % 2 = 1 ∧ d % 2 = 1 := by
    have h := congrArg (fun x : ℕ => x % 2) ed
    rw [Nat.add_mod,km,Nat.mul_mod] at h
    rcases Nat.mod_two_eq_zero_or_one p with u|u <;>
      rcases Nat.mod_two_eq_zero_or_one d with v|v <;> simp [u,v] at h ⊢
  have large : 2*q+1 ≤ p := by
    obtain ⟨j,hj⟩ := dp
    have hj2 : 2 ≤ j := by
      by_contra! h
      have ho := hq.mod_two_eq_one_iff_ne_two.mpr nq
      interval_cases j <;> simp at hj <;> omega
    have : q*2 ≤ q*j := Nat.mul_le_mul_left q hj2
    omega
  have congrp : p ≡ 1 [MOD q] := by
    have e := (Nat.modEq_zero_iff_dvd.mpr dp).add_right 1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p),zero_add] at e
  have congrd : k+1 ≡ d [MOD q] := by
    rw [ed]
    simpa using congrp.mul_right d
  have congk : k ≡ d-1 [MOD q] := by
    simpa using Nat.ModEq.sub (show 1 ≤ k+1 by omega) pd congrd (Nat.ModEq.refl 1)
  have dd : q ∣ (d-1)^2+1 := Nat.modEq_zero_iff_dvd.mp
    (((congk.pow 2).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr div))
  have le := Nat.le_of_dvd (by positivity) dd
  have d3 : 3 ≤ d := by
    by_contra! h
    interval_cases d <;> norm_num at le <;> omega
  have kg : 1 < k := by nlinarith
  refine ⟨p,d,hp,ed,dp,large,d3,dd,cofactor kg eq hq div hp ed large,?_⟩
  have qd : q < d^2 := by nlinarith [show d-1+1=d by omega]
  rw [ed,mul_pow]
  nlinarith only [Nat.mul_lt_mul_of_pos_left qd (by positivity : 0 < 4*q^2),
    Nat.mul_le_mul_right (d^2) (show 4*q^2 ≤ p^2 by nlinarith)]

end TotientBridgeB

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R1_H2_R1_H2_R1.H3 := TotientBridgeB.repeated
