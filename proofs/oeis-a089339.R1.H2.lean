import OMAReductions.R_oeis_a089339_R1

-- Credit: @sashaMSU
open Finset

theorem OMA.solution : OMA.R_oeis_a089339_R1.H2 := by
  classical
  intro A X
  let F (k : ℕ) := (range X).filter fun u => ∃ b : ℕ, A + u = b^k
  refine le_trans (b := ((Icc 2 (Nat.log 2 (A+X))).biUnion F).card)
    (card_le_card ?_) card_biUnion_le
  intro u hu
  obtain ⟨hu, hpow, hn⟩ := mem_filter.mp hu
  obtain ⟨k, hk, hpos, p, _, he, hp⟩ := (isPrimePow_nat_iff_bounded_log _).mp hpow
  have ne : k ≠ 1 := by
    rintro rfl
    rw [pow_one] at he
    exact hn (he.symm ▸ hp)
  have bound : k ≤ Nat.log 2 (A+X) :=
    hk.trans (Nat.log_mono_right (Nat.add_le_add_left (mem_range.mp hu).le _))
  exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, bound⟩, mem_filter.mpr ⟨hu,p,he⟩⟩
