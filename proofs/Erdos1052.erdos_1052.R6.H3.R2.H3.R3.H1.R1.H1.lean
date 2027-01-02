import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R13.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R13.H2.R1
-- Credit: @dogaozden
-- The product formula lemmas come from reduction Erdos1052.erdos_1052.R6.H3.R2.

open OMA.R_Erdos1052_erdos_1052_R6_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3_H1_R1.H1 :=
  fun n => ⟨fun h => ⟨h.2, prod_eq_two_mul h⟩, fun ⟨h0, h⟩ => ⟨by
    have hn := h0.ne'
    rw [Finset.prod_one_add, ← Finset.sum_nbij' (s := Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors)
      (f := fun d => d) (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
      (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
      (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
      (fun d hd => eq_ppart_of_mem_udiv hd),
      ← Finset.sum_erase_add _ _ (self_mem_udiv hn), ← proper_eq_erase] at h
    omega, h0⟩⟩
