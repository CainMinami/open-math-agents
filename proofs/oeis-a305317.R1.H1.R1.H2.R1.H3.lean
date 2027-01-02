import OMAReductions.R_oeis_a305317_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a305317_R1_H1_R1_H2_R1.H3 := by
  intro t m a u p q pq small four cp ep eq
  have mp : 0 < m := by omega
  have au : a < u := by
    have h := Nat.mul_lt_mul_of_pos_left pq mp
    by_contra! bad
    nlinarith [Nat.pow_le_pow_left bad 2]
  let d := u-a
  let s := a+u
  have du : a+d = u := by unfold d; omega
  have dp : 0 < d := by omega
  have ds : d ≤ s := by unfold s; omega
  have prod : d*s = m*(q-p) := by
    have me : m*(q-p)+m*p = m*q := by rw [← Nat.mul_add,Nat.sub_add_cancel pq.le]
    unfold s
    nlinarith [congrArg (fun x : ℕ => x^2) du,show d*u = d*(a+d) by rw [du]]
  let k := m.gcd d
  let w := m/k
  let i := d/k
  have kp : 0 < k := Nat.gcd_pos_of_pos_left _ mp
  have kw : k*w = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m d)
  have ki : k*i = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right m d)
  have ip : 0 < i := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at ki; omega)
  have cop : w.Coprime i := Nat.coprime_div_gcd_div_gcd kp
  have wi : i*s = w*(q-p) := by
    apply Nat.eq_of_mul_eq_mul_left kp
    rw [← mul_assoc,← mul_assoc,ki,kw,prod]
  obtain ⟨j,hj⟩ := cop.dvd_of_dvd_mul_left (show w ∣ i*s from ⟨_,wi⟩)
  have jp : 0 < j := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hj; omega)
  have wp : 0 < w := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at kw; omega)
  have wodd : ¬ 2 ∣ w := by
    intro h
    have sm := h.trans (show w ∣ s from ⟨j,hj⟩)
    have dm : 2 ∣ d := by unfold s at sm; omega
    have km : 2 ∣ k := Nat.dvd_gcd (h.trans ⟨k,by rw [← kw,mul_comm]⟩) dm
    apply four
    rw [← kw]
    exact mul_dvd_mul km h
  have ss : s < k*w := by rw [kw]; exact small
  have jk : j < k := by
    rw [hj,mul_comm k] at ss
    exact Nat.lt_of_mul_lt_mul_left ss
  have wk : 2 < w := by
    have ik : k*i < k*w := by omega
    have := Nat.lt_of_mul_lt_mul_left ik
    omega
  have kl : 2 < k := by
    by_contra! h
    have kd : 2 ∣ d := ⟨i,by rw [←ki,show k = 2 by omega]⟩
    have sd : 2 ∣ s := by unfold s; omega
    rw [hj,show j = 1 by omega,mul_one] at sd
    exact wodd sd
  have cpkw : k.Coprime w := by
    apply Nat.coprime_of_dvd'
    intro r hr rk rw'
    have rd : r ∣ d := rk.trans ⟨i,ki.symm⟩
    have rs : r ∣ s := rw'.trans ⟨j,hj⟩
    have ra : r ∣ 2*a := by
      rw [show 2*a = s-d by unfold s; omega]
      exact Nat.dvd_sub rs rd
    have rc : r.Coprime a := cp.of_dvd_left (rk.trans ⟨w,kw.symm⟩)
    have h2 := rc.dvd_of_dvd_mul_right ra
    exact ((Nat.dvd_prime Nat.prime_two).mp h2).elim
      (fun h => by rw [h]) (fun h => False.elim (wodd (h ▸ rw')))
  have e : i*j = q-p := by
    apply Nat.eq_of_mul_eq_mul_left wp
    rw [mul_left_comm,← hj,wi]
  exact ⟨k,w,i,j,kl,wk,cpkw,kw.symm,ip,jp,by omega,hj,by omega⟩

