import OMAReductions.R_oeis_a203524_R1_H1_R1

/-! Prefix estimate for the column counts in @thatoneguy006's formulation
of @para1lel's pair count. Charge one unit for each empty column. -/
open Finset

theorem OMA.solution : OMA.R_oeis_a203524_R1_H1_R1.H2 := by
  intro w p b n hp hn hb hz
  let S := Icc (p+2) (n+1)
  have misses : (S.filter fun j => w j = 0).card < b := by
    refine lt_of_le_of_lt (card_le_card (filter_subset_filter _ ?_)) hz
    exact Icc_subset_Icc le_rfl hn
  have bound : (∑ _j ∈ S, 1 : ℕ) ≤ ∑ j ∈ S, (w j + if w j = 0 then 1 else 0) := by
    apply sum_le_sum
    intro j _
    split <;> omega
  rw [sum_add_distrib, ← sum_filter] at bound
  simp only [sum_const, smul_eq_mul, mul_one] at bound
  have size : S.card = n+1+1-(p+2) := Nat.card_Icc _ _
  have split : Icc 2 (n+1) = Icc 2 (p+1) ∪ S := by
    ext x
    simp only [S,mem_union,mem_Icc]
    omega
  have disj : Disjoint (Icc 2 (p+1)) S := by
    simp only [S,disjoint_left,mem_Icc]
    omega
  rw [split,sum_union disj]
  omega


