import OMAReductions.R_oeis_a089339_R1

-- Credit: @sashaMSU
open Finset

theorem OMA.solution : OMA.R_oeis_a089339_R1.H1 := by
  classical
  intro A X k hk
  let S := (range X).filter fun u => ∃ b : ℕ, A + u = b^k
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨_, a, ha⟩ := mem_filter.mp (S.min'_mem h)
  -- A gap d between bases forces a gap of at least d² between the powers.
  have cover : S ⊆ (range (X.sqrt+1)).image (fun d => (a+d)^k - A) := by
    intro u hu
    obtain ⟨huX, b, hb⟩ := mem_filter.mp hu
    have le : a ≤ b := by
      by_contra! hlt
      have hp := Nat.pow_lt_pow_left hlt (show k ≠ 0 by omega)
      have := S.min'_le u hu
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have hd : d^2 ≤ d^k := by
      by_cases hz : d = 0
      · simp [hz]
      exact Nat.pow_le_pow_right (by omega) hk
    have gap := pow_add_pow_le (Nat.zero_le a) (Nat.zero_le d) (show k ≠ 0 by omega)
    rw [mem_range] at huX
    refine mem_image.mpr ⟨d, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr ?_)), ?_⟩
    · rw [← sq]
      omega
    · omega
  exact (card_le_card cover).trans (card_image_le.trans_eq (card_range _))
