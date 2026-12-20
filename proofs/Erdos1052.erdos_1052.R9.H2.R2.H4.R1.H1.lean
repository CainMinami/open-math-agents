import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R2_H4_R1

-- Step Erdos1052.erdos_1052.R13.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R13.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H4_R1.H1 := by
  intro n
  have e (h : 0 < n) : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R9.proper_eq_erase, Finset.sum_erase_add _ _ (OMA.R_Erdos1052_erdos_1052_R9.self_mem_udiv h.ne'),
      OMA.R_Erdos1052_erdos_1052_R9.sum_udiv_eq_prod h.ne']
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, by rw [← e h2, h1, two_mul]⟩,
    fun ⟨h2, h⟩ => ⟨by have := e h2; omega, h2⟩⟩
