import OMAReductions.R_oeis_a281977_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Divide by the content of the representing pair. A Bezout identity gives
a root of minus six modulo its primitive norm. In the converse direction
the two congruences make the norm divisible by the modulus, so the short
vector bound forces equality.
-/

private lemma liftRootJ (b c u v : ℤ) (bez : b*u+c*v = 1)
    (hd : 0 < 3*b^2+2*c^2) :
    let D := 3*b^2+2*c^2
    ∃ r : ℤ, 0 ≤ r ∧ r < D ∧ D ∣ r^2+6 ∧ D ∣ r*b-2*c ∧ D ∣ r*c+3*b := by
  intro D
  let R := 2*c*u-3*b*v
  let r := R%D
  let t := R/D
  have E : r + D*t = R := Int.emod_add_mul_ediv R D
  have er : R^2+6 = D*(2*u^2+3*v^2) := by
    unfold R D
    linear_combination -6*(b*u+c*v+1)*bez
  have eb : R*b-2*c = D*(-v) := by
    unfold R D
    linear_combination 2*c*bez
  have ec : R*c+3*b = D*u := by
    unfold R D
    linear_combination -3*b*bez
  refine ⟨r, Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd,
    ⟨2*u^2+3*v^2-t*(r+R), ?_⟩, ⟨-v-t*b, ?_⟩, ⟨u-t*c, ?_⟩⟩
  · linear_combination er + (r+R)*E
  · linear_combination eb + b*E
  · linear_combination ec + c*E

theorem OMA.solution : OMA.R_oeis_a281977_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro M d hM
  constructor
  · rintro ⟨B,C,eq,h3,h0,hcone⟩
    let s : ℤ := B.gcd C
    have hs : 0 < s := by
      have nz : B.gcd C ≠ 0 := by
        intro bad
        obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp bad
        norm_num at eq
        omega
      unfold s
      exact_mod_cast Nat.pos_of_ne_zero nz
    obtain ⟨b,hb⟩ := Int.gcd_dvd_left B C
    obtain ⟨c,hc⟩ := Int.gcd_dvd_right B C
    change B = s*b at hb
    change C = s*c at hc
    let u := B.gcdA C
    let v := B.gcdB C
    have base : s = B*u + C*v := Int.gcd_eq_gcd_ab B C
    have bez : b*u+c*v=1 := by
      apply mul_left_cancel₀ hs.ne'
      linear_combination -base - u*hb - v*hc
    rw [hb,hc] at eq
    rw [hc] at h3 h0
    rw [hb,hc] at hcone
    have fac : M = s^2*(3*b^2+2*c^2) := by rw [eq]; ring
    have hd : 0 < 3*b^2+2*c^2 := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h
      omega
    obtain ⟨r,hr,lt,hr2,e,f⟩ := liftRootJ b c u v bez hd
    exact ⟨s,_,r,b,c,hs,hd,fac,hr,lt,hr2,e,f,hd,by omega,h3,h0,
      by simpa only [mul_assoc] using hcone⟩
  · rintro ⟨s,D,r,b,c,_,hD,fac,_,_,_,e,f,hlo,hhi,h3,h0,hcone⟩
    have div : D ∣ 3*b^2+2*c^2 := by
      rw [show 3*b^2+2*c^2 = b*(r*c+3*b) - c*(r*b-2*c) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right f b) (dvd_mul_of_dvd_right e c)
    have eq : D = 3*b^2+2*c^2 := by
      have le := Int.le_of_dvd hlo div
      by_contra h
      have := Int.le_of_dvd (show 0 < 3*b^2+2*c^2-D by omega) (dvd_sub div (dvd_refl D))
      omega
    exact ⟨s*b,s*c,by rw [fac,eq]; ring,h3,h0,by simpa only [mul_assoc] using hcone⟩
