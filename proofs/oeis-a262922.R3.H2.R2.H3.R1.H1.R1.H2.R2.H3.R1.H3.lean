import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2_H3_R1
import Mathlib

open Finset OMA.S_oeis_a262922

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2_H3_R1.H3 := by
  intro R t ht
  let Q := 1 + (2*t+2)*(R+2*t+2)
  have hQ : 0 < Q := by dsimp [Q]; omega
  refine ⟨Q^t,?_⟩
  intro e b g k j hk hj add step dv dm big
  have recu : ∀ h, k+1 ≤ h → h ≤ j → ∃ P A x y : ℕ, 0 < P ∧
      P ≤ Q^(h-k) ∧ x ≤ Q^(h-k) ∧ y ≤ Q^(h-k) ∧
      P*e h + y = b k + x + A*(2*j+2) := by
    intro h hh
    induction h, hh using Nat.le_induction with
    | base =>
      intro _
      refine ⟨1,1,R+1,2*(j-k),by omega,?_,?_,?_,?_⟩
      · exact one_le_pow₀ hQ
      · rw [show k+1-k = 1 by omega, pow_one]
        dsimp [Q]
        nlinarith
      · rw [show k+1-k = 1 by omega, pow_one]
        dsimp [Q]
        nlinarith [show j-k ≤ t by omega]
      · rw [add k le_rfl,one_mul,one_mul]
        omega
    | succ h hh ih =>
      intro h'
      obtain ⟨P,A,x,y,hP,hP',hx,hy,he⟩ := ih (by omega)
      have sd : ∃ d p : ℕ, 0 < d ∧ d ≤ 2*t ∧ p ≤ 1 ∧
          d*b h = e h + p*(2*h+2+R) := by
        obtain ⟨hgt, hs⟩ := step h hh h'
        rcases hs with u|u
        · exact ⟨1,1,by omega,by omega,le_rfl,by rw [one_mul,one_mul]; omega⟩
        · exact ⟨g h,0,by omega,hgt,by omega,by rw [zero_mul,Nat.add_zero,u.2]⟩
      obtain ⟨d,p,hd,hd',hp,hb⟩ := sd
      refine ⟨P*d,A+P*(p+d),x+P*(p*R+d*(R+1)),y+P*((p+d)*(2*(j-h))),
        by positivity,?_,?_,?_,?_⟩
      · rw [show h+1-k = h-k+1 by omega,pow_succ]
        exact Nat.mul_le_mul hP' (by dsimp [Q]; nlinarith)
      · rw [show h+1-k = h-k+1 by omega,pow_succ,show Q^(h-k)*Q =
          Q^(h-k)+Q^(h-k)*((2*t+2)*(R+2*t+2)) by dsimp [Q]; ring]
        refine Nat.add_le_add hx (Nat.mul_le_mul hP' ?_)
        have h0 := Nat.mul_le_mul_right R hp
        have h1 := Nat.mul_le_mul_right (R+1) hd'
        nlinarith
      · rw [show h+1-k = h-k+1 by omega,pow_succ,show Q^(h-k)*Q =
          Q^(h-k)+Q^(h-k)*((2*t+2)*(R+2*t+2)) by dsimp [Q]; ring]
        exact Nat.add_le_add hy (Nat.mul_le_mul hP' (Nat.mul_le_mul (by omega) (by omega)))
      · rw [add h (by omega)]
        have hjh : h+(j-h) = j := by omega
        calc
          _ = P*(d*b h)+y+P*d*(2*(h+(j-h))+3+R)+P*p*(2*(j-h)) := by ring
          _ = (P*e h+y)+P*p*(2*(h+(j-h))+2+R)+P*d*(2*(h+(j-h))+3+R) := by rw [hb]; ring
          _ = _ := by rw [he,hjh]; ring
  obtain ⟨P,A,x,y,_,_,hx,hy,he⟩ := recu j hk le_rfl
  have hd : Q^(j-k) ≤ Q^t := Nat.pow_le_pow_right hQ (by omega)
  have hh : g j ∣ b k+x-y := by
    have hl : g j ∣ b k+x+A*(2*j+2)-y := by
      rw [← he,Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_right dv _
    rw [show b k+x+A*(2*j+2)-y = b k+x-y + A*(2*j+2) by omega] at hl
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right dm A)).mp hl
  have := Nat.le_of_dvd (by omega) hh
  omega
