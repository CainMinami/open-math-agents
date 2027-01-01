import OMAReductions.R_mo_80690_R1_H2_R1

/-
Step mo-80690.R1.H2.R1.H2: Erdős-Straus conjecture for even integers n > 10000.
Credit: @granaria

For even n = m + m (m > 0), 4 / (m + m) = 2 / m = 1 / m + 1 / (m + 1) + 1 / (m * (m + 1)).
-/

theorem OMA.solution : OMA.R_mo_80690_R1_H2_R1.H2 := by
  intro n hn heven
  obtain ⟨m, rfl⟩ := heven
  have hm : 0 < m := by omega
  refine ⟨m, m + 1, m * (m + 1), hm, by omega, Nat.mul_pos hm (by omega), ?_⟩
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring
