import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R2_H3_R1

-- Step Erdos1052.erdos_1052.R13.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R13.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R2_H3_R1.H1 := by
  intro n
  have e (h : 0 < n) : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R6_H3_R2.proper_eq_erase, Finset.sum_erase_add _ _ (OMA.R_Erdos1052_erdos_1052_R6_H3_R2.self_mem_udiv h.ne'),
      Finset.prod_one_add]
    exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => Finset.mem_powerset.2 (Nat.primeFactors_mono (OMA.R_Erdos1052_erdos_1052_R6_H3_R2.mem_udiv.1 hd).1 h.ne'))
      (fun S hS => OMA.R_Erdos1052_erdos_1052_R6_H3_R2.ppart_mem_udiv h.ne' (Finset.mem_powerset.1 hS))
      (fun d hd => (OMA.R_Erdos1052_erdos_1052_R6_H3_R2.eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => OMA.R_Erdos1052_erdos_1052_R6_H3_R2.primeFactors_ppart (Finset.mem_powerset.1 hS))
      (fun d hd => OMA.R_Erdos1052_erdos_1052_R6_H3_R2.eq_ppart_of_mem_udiv hd)
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, by rw [← e h2, h1, two_mul]⟩,
    fun ⟨h2, h⟩ => ⟨by have := e h2; omega, h2⟩⟩
