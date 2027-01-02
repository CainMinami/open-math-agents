import OMAReductions.R_mo_508497_R1_H1_R1
import Mathlib

/-!
Write r for the order of x and g for gcd(r,n). After cancelling g,
the remaining parts of n and r are coprime. Any prime in n/g can
therefore shorten the test exponent n times the period of x^n.
-/

theorem OMA.solution : OMA.R_mo_508497_R1_H1_R1.H1 := by
  intro G inst x n hn
  rw [orderOf_pow' x hn.ne']
  let r := orderOf x
  let g := r.gcd n
  have hg : g ∣ n := Nat.gcd_dvd_right _ _
  have hr : g ∣ r := Nat.gcd_dvd_left _ _
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  constructor
  · intro h
    have hne : n / g ≠ 1 := by
      intro he
      have e := Nat.mul_div_cancel' hg
      rw [he, mul_one] at e
      exact h ((dvd_of_eq e.symm).trans hr)
    obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd hne
    have hgl := (Nat.dvd_div_iff_mul_dvd hg).mp hd
    have hln : l ∣ n := (dvd_mul_left l g).trans hgl
    have hlg : g ∣ n / l := (Nat.dvd_div_iff_mul_dvd hln).mpr
      (by rw [mul_comm]; exact hgl)
    have hco : (r / g).Coprime (n / g) := Nat.coprime_div_gcd_div_gcd hpos
    refine ⟨l,hl,hln,?_,orderOf_dvd_iff_pow_eq_one.mp ?_⟩
    · intro hld
      exact hl.not_dvd_one ((Nat.dvd_gcd hld hd).trans (dvd_of_eq hco.gcd_eq_one))
    · change r ∣ n / l * (r / g)
      have hh : g * (r / g) ∣ n / l * (r / g) := mul_dvd_mul hlg (dvd_refl _)
      rwa [Nat.mul_div_cancel' hr] at hh
  · rintro ⟨l,hl,hd,hnl,he⟩ hnr
    have h : n ∣ n / l * (r / g) := hnr.trans (orderOf_dvd_iff_pow_eq_one.mpr he)
    have hh : n / l * l ∣ n / l * (r / g) := by rwa [Nat.div_mul_cancel hd]
    exact hnl (Nat.dvd_of_mul_dvd_mul_left (Nat.div_pos (Nat.le_of_dvd hn hd) hl.pos) hh)
