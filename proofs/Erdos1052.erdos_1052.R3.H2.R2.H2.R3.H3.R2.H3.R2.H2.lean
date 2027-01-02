import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R2
-- Credit: @ewre324
-- Shorter proof of the same statement (the earlier body was a copy of the proof named in the Source line).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/265b21151df33a821001ff8d605778646a2805aa/proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R2.H2 := by
  intro n hn ha hP
  rw [← Nat.factorization_def n Nat.prime_two] at ha ⊢
  have ho := (Nat.even_pow.2 ⟨even_two, (by omega : n.factorization 2 ≠ 0)⟩).add_one
  constructor
  · refine (Nat.Coprime.pow_right (n.factorization 2 + 1)
      (Nat.coprime_two_right.2 ho)).dvd_of_dvd_mul_left ?_
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2), ← hP, add_comm]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2
      ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').2 ha, hn.ne'⟩)
  · have hv := congrArg (fun m => m.factorization 2) hP
    simp only [Nat.factorization_prod fun p _ => (by omega : 1 + p ^ n.factorization p ≠ 0),
      Nat.factorization_mul two_ne_zero hn.ne', Finsupp.coe_add, Pi.add_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, Nat.prime_two.factorization_self] at hv
    rw [Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization 2) _
      (Nat.factorization_eq_zero_of_not_dvd
        (add_comm 1 (2 ^ n.factorization 2) ▸ ho.not_two_dvd_nat)), hv, add_comm]
