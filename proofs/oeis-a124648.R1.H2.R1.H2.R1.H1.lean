import OMAReductions.R_oeis_a124648_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_oeis_a124648_R1_H2_R1_H2_R1.H1 := by
  intro B b I A sub u
  let f := fun x => (B.filter fun n => b n = x).card
  calc
    _ = ∑ x ∈ A, f x := (sum_card_fiberwise_eq_card_filter B A b).symm
    _ ≤ ∑ x ∈ A, (u + (f x - u)) := sum_le_sum fun _ _ => by omega
    _ = A.card*u + ∑ x ∈ A, (f x - u) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul]
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => Nat.zero_le _)) _

