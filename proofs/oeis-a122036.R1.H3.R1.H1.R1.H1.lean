import OMAReductions.R_oeis_a122036_R1_H3_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

private theorem geo_scale {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p^a) * (p-1) + 1 = p^(a+1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := hp.one_lt
  induction a with
  | zero => simp; omega
  | succ a ih =>
    rw [sum_range_succ, Nat.add_mul, pow_succ p (a+1)]
    have := Nat.mul_sub_left_distrib (p^(a+1)) p 1
    rw [Nat.mul_one] at this
    have hl := Nat.mul_le_mul_left (p^(a+1)) (by omega : 1 ≤ p)
    rw [Nat.mul_one] at hl
    omega

private theorem arith {m p a s δ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : 0 < a) (hδ : 2 ≤ δ)
    (he : sigma 1 (p^a) * s = 2 * (p^a * m) + δ) :
    2 * (p-1) * m < p*s ∧ s + p*(s) ≤ 2*p*m + δ ∧
    p^a * (p*s - 2*(p-1)*m) = s + (p-1)*δ := by
  have gs := geo_scale hp a
  rw [pow_succ] at gs
  have key : p^a * (p*s) = p^a * (2*(p-1)*m) + (s + (p-1)*δ) := by
    calc
      _ = (sigma 1 (p^a) * (p-1) + 1) * s := by rw [gs]; ring
      _ = (sigma 1 (p^a) * s) * (p-1) + s := by ring
      _ = _ := by rw [he]; ring
  have pos : 0 < (p-1)*δ := Nat.mul_pos (by omega) (by omega)
  have lo : 2*(p-1)*m < p*s := by
    by_contra! h
    have := Nat.mul_le_mul_left (p^a) h
    omega
  have eq : p^a * (p*s - 2*(p-1)*m) = s + (p-1)*δ := by
    rw [Nat.mul_sub_left_distrib, key, Nat.add_sub_cancel_left]
  have hpa : p ≤ p^a := by simpa using Nat.pow_le_pow_right hp.pos ha
  have hi := Nat.mul_le_mul_right (p*s - 2*(p-1)*m) hpa
  rw [eq, Nat.mul_sub_left_distrib] at hi
  have aux : (p-1) * (s+p*s) ≤ (p-1) * (2*p*m+δ) := by
    have h : p*(p*s) ≤ s + (p-1)*δ + p*(2*(p-1)*m) := by omega
    have ep : p-1+1 = p := by omega
    nlinarith only [h, congrArg (fun x => x * (p*s)) ep, congrArg (fun x => x * s) ep]
  exact ⟨lo, Nat.le_of_mul_le_mul_left aux (by omega), eq⟩

theorem OMA.solution : OMA.R_oeis_a122036_R1_H3_R1_H1_R1.H1 := by
  intro m p a δ hp h3 ha hm hfree least hδ hlt he
  let s := sigma 1 m
  let d := 2*m-s
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨lo,hi,key⟩ := arith hp h3 ha hδ he
  change 2*(p-1)*m < p*s at lo
  change s + p*s ≤ 2*p*m + δ at hi
  have dist : 2*(p-1)*m + 2*m = 2*p*m := by
    have ep : p-1+1 = p := by omega
    nlinarith only [congrArg (fun x => 2*x*m) ep]
  have ne : m ≠ 1 := by
    intro h
    have hu : s = 1 := by simp [s,h,sigma_one_apply]
    rw [h,hu, Nat.mul_one, Nat.mul_one] at lo
    omega
  have small : p < m.minFac :=
    lt_of_le_of_ne (least ne) (fun eq => hfree (by rw [eq]; exact m.minFac_dvd))
  have nprime : ¬ m.Prime := by
    intro pr
    have sm : s = 1+m := by
      simp [s, sigma_one_apply, pr.divisors, Ne.symm ne]
    have pm := small.trans_le (Nat.minFac_le_of_dvd (by omega : 2 ≤ m) (dvd_refl m))
    rw [sm] at lo
    have := Nat.mul_le_mul_right m h3
    nlinarith
  have sq := (Nat.pow_le_pow_left small.le 2).trans (Nat.minFac_sq_le_self hm nprime)
  have pd : p+s ≤ 2*m := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h hp.pos
    nlinarith
  have ds : d + s = 2*m := Nat.sub_add_cancel (by omega)
  have hd : p ≤ d := by omega
  have pdist : p*d + p*s = 2*p*m := by
    rw [← Nat.mul_add, ds]; ring
  have plt : p*d < 2*m := by omega
  have qlo : p-1 ≤ s/d := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  have qhi : s/d < p+1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have recp : p = 2*(s/d/2)+1 := by omega
  have eq : p^a * (2*m-p*d) = s + (p-1)*δ := by
    change p^a * (p*s - 2*(p-1)*m) = s + (p-1)*δ at key
    rw [← key, show 2*m-p*d = p*s - 2*(p-1)*m by omega]
  have res : s % p = δ := by
    have dv : p ∣ p^a * (2*m-p*d) := dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') _
    have add : s + δ*p = δ + p^a * (2*m-p*d) := by
      rw [eq]
      have ep : p-1+1 = p := by omega
      nlinarith only [congrArg (fun x => x*δ) ep]
    have r := congrArg (fun x => x%p) add
    change (s + δ*p)%p = (δ + p^a * (2*m-p*d))%p at r
    rw [Nat.add_mul_mod_self_right, Nat.add_mod δ, Nat.mod_eq_zero_of_dvd dv,
      Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hlt] at r
    exact r
  have nd : ¬ p ∣ 2*m - p*d := by
    intro dvd
    have dv := Nat.dvd_add dvd (dvd_mul_right p d)
    rw [Nat.sub_add_cancel plt.le] at dv
    exact (hp.dvd_mul.mp dv).elim (fun h => (by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)) hfree
  refine ⟨sq, small, hd, plt, recp, res, ?_⟩
  rw [← eq]
  exact Nat.ordCompl_pow_mul_of_not_dvd a hp nd
