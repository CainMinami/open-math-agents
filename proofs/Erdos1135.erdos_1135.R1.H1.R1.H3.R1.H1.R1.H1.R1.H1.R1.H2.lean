import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

-- Credit: @jmillertasirio

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n _ _ hn hm h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have : n = 223 := by
    refine of_decide_eq_true ((List.all_eq_true (p := fun x : ℕ =>
      decide (x ≤ 301 → x % 27 ∈ [1,4,7,10,16,19,25] → x = 223))).mp ?_ n h) hn hm
    decide +kernel
  subst n
  exact ⟨50, by decide +kernel⟩
