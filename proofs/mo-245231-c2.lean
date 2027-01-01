import OMAStatements.S_mo_245231_c2

theorem OMA.solution : type_of% @OMA.S_mo_245231_c2.main := by
  intro n hn Ω ho hb hne hc H hH hi hcomp J D A model gen C ε a hC he ha hsmall hp hk hbound x
  obtain ⟨c, dc, hx⟩ := hp x
  have hd (w : H) : ‖D w‖ ≤ ‖w‖ := by
    nlinarith [model.2 w, sq_nonneg ‖J w‖, norm_nonneg w, norm_nonneg (D w)]
  have b := (hd _).trans ((hbound (x - c)).trans (mul_le_mul_of_nonneg_left hx he))
  have ma : A (x - c) = A x - A c := by
    have sub (T : H →ₗ.[ℝ] H) (u v : T.domain) : T (u - v) = T u - T v := by
      cases T with
      | mk dom f => exact map_sub f u v
    exact sub A x c
  rw [map_add, map_smul, ma, Submodule.coe_sub, map_sub, map_sub, dc,
    hk c dc, sub_zero, sub_zero] at b
  have h := (real_inner_le_norm (D (A x) + a • D (x : H)) (D (x : H))).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have bound : inner ℝ ((D.adjoint.comp D) (A x)) (x : H) ≤
      -(a - ε * C) * ‖D (x : H)‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    linarith only [h]
  exact ⟨bound, bound.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr hsmall)) (sq_nonneg _))⟩
