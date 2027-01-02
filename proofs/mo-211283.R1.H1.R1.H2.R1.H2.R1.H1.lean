import OMAReductions.R_mo_211283_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mo_211283_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro b _hlo hhi hex _hmod
  rcases hex with ⟨a, ha, rfl⟩
  have hpow : 3 ^ 12 ≤ a ^ 12 := Nat.pow_le_pow_left ha 12
  have hthree : (3 : ℕ) ^ 12 = 531441 := by decide
  rw [hthree] at hpow
  omega
