import OMAReductions.R_oeis_a099119_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a099119_R1_H2_R1_H2_R1.H3 := by
  intro X Y P Q d B g F z zp px qy big side prod cop D W
  have det : D = (X+Y)^2 := by
    unfold D
    rw [← prod,Nat.mul_div_cancel _ zp]
    rcases side with h|h <;> rw [h] <;> ring
  have w : W = X+Y := by unfold W;rw [det,Nat.sqrt_eq']
  rw [w,det]
  rcases side with h|h
  · have hi : X+Y+d = 2*X := by omega
    have lo : X+Y-d = 2*Y := by omega
    rw [hi,lo,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact ⟨rfl,by omega,cop,Or.inl ⟨Nat.mul_dvd_mul_left 2 px,Nat.mul_dvd_mul_left 2 qy⟩⟩
  · have hi : X+Y+d = 2*Y := by omega
    have lo : X+Y-d = 2*X := by omega
    rw [hi,lo,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),Nat.gcd_comm Y]
    exact ⟨rfl,by omega,cop,Or.inr ⟨Nat.mul_dvd_mul_left 2 px,Nat.mul_dvd_mul_left 2 qy⟩⟩
