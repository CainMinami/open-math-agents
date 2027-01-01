import OMAReductions.R_oeis_a020481_R1

open Finset

theorem OMA.solution : OMA.R_oeis_a020481_R1.H2 := by
  classical
  intro x
  let T := Icc 1 x.sqrt ×ˢ Icc 1 (Nat.log 2 x)
  refine le_trans (b := (T.image fun t => t.1 ^ t.2).card) (card_le_card ?_) ?_
  · intro m hm
    obtain ⟨hm,hp,hnp⟩ := mem_filter.mp hm
    obtain ⟨a,k,ha,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hp
    have hu := (mem_Icc.mp hm).2
    have hk' : 2 ≤ k := by
      by_contra! h
      rw [show k = 1 by omega, pow_one] at hnp
      exact hnp ha
    refine mem_image.mpr ⟨(a,k), mem_product.mpr ⟨mem_Icc.mpr ⟨ha.pos, ?_⟩,
      mem_Icc.mpr ⟨hk, ?_⟩⟩, rfl⟩
    · exact Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right ha.pos hk').trans hu)
    · exact Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.pow_le_pow_left ha.two_le k).trans hu)
  · exact card_image_le.trans (by simp [T])

