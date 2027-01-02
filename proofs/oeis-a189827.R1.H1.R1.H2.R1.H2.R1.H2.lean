import OMAReductions.R_oeis_a189827_R1_H1_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a189827_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro e he l hl
  have hodd : 3^e % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have h3 : 3^e % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
  have hge : 3 ≤ 3^e := by
    have : 3^1 ≤ 3^e := Nat.pow_le_pow_right (by norm_num) he
    simpa using this
  have hl2 := hl.two_le
  generalize 3^e = X at *
  by_cases hA : l ∣ X - 2
  · refine ⟨1, ?_⟩
    intro h
    rcases (Nat.Prime.dvd_mul hl).mp h with h | h
    · have : l ≤ 2 := Nat.le_of_dvd (by norm_num) (by simpa using h)
      have hl2' : l = 2 := by omega
      subst hl2'
      omega
    · have hB : l ∣ 2*X - 2 := by
        have : X*1 + (X - 2) = 2*X - 2 := by omega
        rw [this] at h; exact h
      have hd : l ∣ 2 := by
        have := Nat.dvd_sub hB (Nat.dvd_mul_left_of_dvd hA 2)
        have e : 2*X - 2 - 2*(X - 2) = 2 := by omega
        rwa [e] at this
      have : l ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      have hl2' : l = 2 := by omega
      subst hl2'
      omega
  · refine ⟨0, ?_⟩
    intro h
    rcases (Nat.Prime.dvd_mul hl).mp h with h | h
    · have : l ≤ 1 := Nat.le_of_dvd (by norm_num) (by simpa using h)
      omega
    · exact hA (by simpa using h)
