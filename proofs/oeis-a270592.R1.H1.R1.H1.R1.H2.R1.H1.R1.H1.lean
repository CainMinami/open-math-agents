import OMAReductions.R_oeis_a270592_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a270592 OMA.R_oeis_a270592_R1

theorem OMA.solution : OMA.R_oeis_a270592_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n p q hg hgap
  let S := (p + 1).primeFactors ∩ (q + 1).primeFactors
  have hl : prim n ≤ ∏ r ∈ S, r := by
    have hc : S.card = n := hg.2
    rw [← hc]
    exact prim_le_prod (fun _ hr => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hr).1)
  have hpq : p < q := hg.1.2.2.1
  have hpos : 0 < q - p := Nat.sub_pos_of_lt hpq
  have heq : q - p = ∏ r ∈ S, r := by
    obtain ⟨k, hk⟩ := prod_inter_primeFactors_dvd hpq
    change q - p = (∏ r ∈ S, r) * k at hk
    rcases k with _ | _ | k
    · simp only [Nat.mul_zero] at hk
      omega
    · simpa using hk
    · have hh := Nat.mul_le_mul hl (show 2 ≤ k + 2 by omega)
      rw [← hk, Nat.mul_comm (prim n)] at hh
      exact (hgap.not_ge hh).elim
  refine ⟨heq, ?_⟩
  rw [heq]
  exact dvd_trans
    (Finset.prod_dvd_prod_of_subset S (p + 1).primeFactors (fun r => r)
      (fun _ hr => (Finset.mem_inter.mp hr).1))
    (Nat.prod_primeFactors_dvd (p + 1))
