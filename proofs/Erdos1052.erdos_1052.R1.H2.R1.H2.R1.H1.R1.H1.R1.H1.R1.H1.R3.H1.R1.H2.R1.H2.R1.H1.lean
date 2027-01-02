import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R1.H2.R1.H2.R1
-- Credit: @cristianuibar
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔     0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro n
  have e (h : 0 < n) := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add h.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod h.ne')
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, by rw [← e h2, h1, two_mul]⟩,
    fun ⟨h2, h⟩ => ⟨by have := e h2; omega, h2⟩⟩
