import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R2

-- Credit: @longvvy

/-! An upper bound for the combined deficit of three Euler factors. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R2.H1 := by
  intro A B x p q D hA hp hpq hpx hx h hD
  rcases Nat.lt_or_ge A B with hAB | hAB
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hAB
    rw [show A + d + 1 - A = d + 1 by omega] at hD
    have h' : p * ((x+1)*A*(1+p)*(1+q)) = p * (x*(A+d+1)*p*q) := by rw [h]
    have t1 := Nat.mul_le_mul_left A (Nat.mul_le_mul_right ((1+p)*(1+q)) hpx)
    have t2 : A * (x*p*(1+q)) ≤ A * ((x+1)*(1+p)*(1+q)) := by gcongr <;> omega
    have t3 : A * (x*p*p) ≤ A * ((x+1)*(1+p)*(1+q)) := by gcongr <;> omega
    have := Nat.le_of_mul_le_mul_left (show x*p*q*(p*(d+1)) ≤ x*p*q*(3*(A+d+1)) by linarith)
      (Nat.mul_pos (Nat.mul_pos hx hp) (hp.trans_le hpq))
    have := Nat.le_of_mul_le_mul_right (show p*(d+1) ≤ 3*D*(d+1) by linarith) d.succ_pos
    omega
  · simp only [Nat.sub_eq_zero_of_le hAB, mul_zero, Nat.le_zero] at hD
    simp [hD, hA.ne'] at h
