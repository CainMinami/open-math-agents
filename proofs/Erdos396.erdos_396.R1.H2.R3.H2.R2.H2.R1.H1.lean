import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1

/-!
# Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H1

With `d` the base-`p` digit of `m` at position `j - 1`, `m % p ^ j = m % p ^ (j - 1) + p ^ (j - 1) d` (`Nat.mod_pow_succ`), so `p ≤ 2 d` gives `p ^ j ≤ 2 (m % p ^ j)`: every large-digit position is a carry position.
-/

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1.H1 := by
  intro m p _ _
  refine Finset.card_le_card (Finset.monotone_filter_right _ fun j hj h => ?_)
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have := (Finset.mem_Ico.1 hj).1; omega⟩
  rw [Nat.add_sub_cancel] at h
  rw [Nat.mod_pow_succ, pow_succ]
  nlinarith [Nat.mul_le_mul_left (p ^ k) h, Nat.zero_le (m % p ^ k)]
