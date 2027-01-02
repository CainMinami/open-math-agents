import OMAReductions.R_oeis_a262941_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Splitting the triangular summand into two norm forms. -/

theorem OMA.solution : OMA.R_oeis_a262941_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro m a b ha he
  have par (x : ℕ) : x^2%8 = 0 ∨ x^2%8 = 1 ∨ x^2%8 = 4 := by
    rw [Nat.pow_mod]
    exact (by decide : ∀ t : ℕ, t < 8 → t^2%8 = 0 ∨ t^2%8 = 1 ∨ t^2%8 = 4)
      _ (Nat.mod_lt _ (by decide))
  have aux (x : ℕ) (hx : x^2%8 = 0) : 4 ∣ x := by
    rw [Nat.pow_mod] at hx
    have hw := (by decide : ∀ t : ℕ, t < 8 → t^2%8 = 0 → 4 ∣ t)
      _ (Nat.mod_lt x (by decide)) hx
    omega
  have hp : a^2%2 = a%2 := by
      rw [Nat.pow_mod]
      exact (by decide : ∀ t : ℕ, t < 2 → t^2%2 = t) _ (Nat.mod_lt _ (by decide))
  have odd : a%2 = 1 := by omega
  have hd : 4 ∣ b := by
    apply aux
    rcases he with ⟨he,_⟩ | ⟨he,hr⟩
    · have hpa := par a
      have hpb := par b
      omega
    · omega
  obtain ⟨y,rfl⟩ := hd
  obtain ⟨z,hz⟩ := (show 2 ∣ a-1 by omega)
  have hza : a = 2*z+1 := by omega
  have hz0 : 0 < z := by omega
  have ht := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one z)
  rw [hza] at he
  rcases he with h|h
  · exact ⟨1,y,z,Or.inl rfl,hz0,by nlinarith [h.1]⟩
  · exact ⟨2,y,z,Or.inr rfl,hz0,by nlinarith [h.1]⟩

