import OMAReductions.R_oeis_a305931_c2_R2

open Finset

theorem OMA.solution : OMA.R_oeis_a305931_c2_R2.H3 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    let S := (range (10^m)).filter fun v => ∀ i : Fin m, v / 10^i.val % 10 ≠ 0
    let T := S ×ˢ Icc 1 9
    refine le_trans (b := (T.image fun p => p.1 * 10 + p.2).card) (card_le_card ?_) ?_
    · intro v hv
      obtain ⟨hl,hd⟩ := mem_filter.mp hv
      have h := mem_range.mp hl
      rw [pow_succ] at h
      have h0 : v % 10 ≠ 0 := by simpa using hd 0
      refine mem_image.mpr ⟨(v / 10, v % 10), mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr h), ?_⟩,
        mem_Icc.mpr (by omega)⟩, ?_⟩
      · intro i
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hd i.succ
      · exact Nat.div_add_mod' v 10
    · refine card_image_le.trans ?_
      rw [card_product, pow_succ]
      exact Nat.mul_le_mul ih (by decide)

