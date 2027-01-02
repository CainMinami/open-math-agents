import OMAReductions.R_oeis_a349997_R1

/-! Endpoint comparison for the primorial increment in @thatoneguy006's formulation. -/
open OMA.S_oeis_a349997 Finset

theorem OMA.solution : OMA.R_oeis_a349997_R1.H3 := by
  intro j hj
  let S := (Icc (j^2) ((j+1)^2)).filter Nat.Prime
  let T := (range (j^2-1+1)).filter Nat.Prime
  have one : 1 ≤ j^2 := by nlinarith
  have le : j^2 ≤ (j+1)^2 := by nlinarith
  have split : (range ((j+1)^2+1)).filter Nat.Prime = T ∪ S := by
    ext p
    simp only [T,S,mem_union,mem_filter,mem_range,mem_Icc]
    by_cases h : p.Prime <;> simp only [h, and_true, and_false, or_self] <;> omega
  have hd : Disjoint T S := by
    apply disjoint_left.mpr
    intro p hp h
    have := mem_range.mp (mem_filter.mp hp).1
    have := (mem_Icc.mp (mem_filter.mp h).1).1
    omega
  have fac : primorial ((j+1)^2) = primorial (j^2-1) * ∏ p ∈ S, p := by
    unfold primorial
    rw [split,prod_union hd]
  dsimp only
  rw [fac]
  change _ * (j^2)^S.card ≤ _ ∧ _ ≤ _ * ((j+1)^2)^S.card
  rw [← prod_const, ← prod_const]
  constructor
  · apply Nat.mul_le_mul_left
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (mem_Icc.mp (mem_filter.mp hp).1).1
  · apply Nat.mul_le_mul_left
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (mem_Icc.mp (mem_filter.mp hp).1).2


