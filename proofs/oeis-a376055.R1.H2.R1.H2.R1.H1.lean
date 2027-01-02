import OMAReductions.R_oeis_a376055_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a376055_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a376055_R1_H2_R1_H2_R1.H1
  intro p a b hp ha hb x y
  let _ : Fact p.Prime := ⟨hp⟩
  have dx : p^x ∣ a := pow_padicValNat_dvd
  have dy : p^y ∣ b := pow_padicValNat_dvd
  have bound (k : ℕ) (h : p^k ∣ a+b) : k ≤ padicValNat p (a+b) :=
    (padicValNat_dvd_iff_le (by omega : a+b ≠ 0)).mp h
  split
  next e =>
    let u := a/p^x + b/p^y
    have hu : p^x*u = a+b := by
      unfold u
      rw [Nat.mul_add,Nat.mul_div_cancel' dx,e,Nat.mul_div_cancel' dy]
    have dv : p^(x + padicValNat p u) ∣ a+b := by
      rw [pow_add,← hu]
      exact Nat.mul_dvd_mul_left _ pow_padicValNat_dvd
    exact (bound _ dv).trans (Nat.le_add_right _ _)
  next e =>
    have d := bound (min x y) (dvd_add ((pow_dvd_pow p (min_le_left x y)).trans dx)
      ((pow_dvd_pow p (min_le_right x y)).trans dy))
    omega

