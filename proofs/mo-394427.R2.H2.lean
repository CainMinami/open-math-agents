import OMAReductions.R_mo_394427_R2

-- Credit: @sashaMSU
open OMA.S_mo_394427 OMA.R_mo_394427_R2
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_mo_394427_R2.H2 := by
  intro n v hv x h
  by_contra hx
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun k => ⟪v k, x⟫) Finset.univ_nonempty
  let i := j - 1
  have hij : i + 1 = j := sub_add_cancel _ _
  have hne : i ≠ j := by
    intro he
    exact vertex_ne hv i (congrArg v (he.trans hij.symm))
  obtain ⟨t, ht⟩ := h i
  rw [hij] at ht
  obtain ⟨u, hu⟩ := h j
  have hpos : 0 < ⟪x, x⟫ := real_inner_self_pos.mpr hx
  have ht' : t < 0 := by
    by_contra! hn
    have e := congrArg (fun y => ⟪y, x⟫) ht
    rw [real_inner_smul_left, inner_sub_left] at e
    rw [← e] at hpos
    exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hn
      (sub_nonpos.mpr (hj i (Finset.mem_univ _))))
  have hu' : 0 < u := by
    by_contra! hn
    have e := congrArg (fun y => ⟪y, x⟫) hu
    rw [real_inner_smul_left, inner_sub_left] at e
    rw [← e] at hpos
    exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg hn
      (sub_nonneg.mpr (hj (j+1) (Finset.mem_univ _))))
  -- Both edges reach the point v j - (u-t)⁻¹ • x in their interiors.
  have hd : 0 < u - t := by linarith
  let s := u / (u - t)
  have hs : 0 < s := div_pos hu' hd
  have hs' : s < 1 := (div_lt_one hd).mpr (by linarith)
  have he : AffineMap.lineMap (v i) (v (i+1)) s =
      AffineMap.lineMap (v j) (v (j+1)) s := by
    rw [hij, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    have ha : 1 - s = -(u-t)⁻¹ * t := by
      dsimp [s]
      field_simp
      ring
    calc
      _ = v j - (u-t)⁻¹ • (t • (v i - v j)) := by
        conv_lhs => rhs; rw [show s = 1 - -(u-t)⁻¹ * t by linarith]
        rw [ha]
        module
      _ = _ := by
        rw [ht, ← hu]
        dsimp [s]
        simp only [div_eq_mul_inv]
        module
  have hm (k : Fin (n+3)) : AffineMap.lineMap (v k) (v (k+1)) s ∈ edge v k := by
    rw [edge, segment_eq_image_lineMap]
    exact Set.mem_image_of_mem _ ⟨hs.le, hs'.le⟩
  have hit := (hv.2 i j hne ⟨hm i, he.symm ▸ hm j⟩).1
  rcases Set.mem_insert_iff.mp hit with hl | hr
  · exact hs.ne' ((AffineMap.lineMap_eq_left_iff.mp hl).resolve_left (vertex_ne hv i))
  · exact hs'.ne ((AffineMap.lineMap_eq_right_iff.mp (Set.mem_singleton_iff.mp hr)).resolve_left
      (vertex_ne hv i))

