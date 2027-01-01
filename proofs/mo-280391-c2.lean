import OMAStatements.S_mo_280391_c2

open OMA.S_mo_280391_c2
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_280391_c2.main := by
  intro n hn X hconn hb _
  constructor
  · by_cases h : X.Nontrivial
    · obtain ⟨u, hu, w, hw, huw⟩ := h
      have hp := lt_of_lt_of_le (dist_pos.mpr huw) (Metric.dist_le_diam_of_mem hb hu hw)
      have hex : ∃ a ∈ X, ∃ b ∈ X, 2 * Metric.diam X / 3 < dist b a := by
        by_contra! hsmall
        have hle : Metric.diam X ≤ 2 * Metric.diam X / 3 :=
          Metric.diam_le_of_forall_dist_le (by positivity) (fun x hx y hy => hsmall y hy x hx)
        linarith
      obtain ⟨a, ha, b, hb', hab⟩ := hex
      rw [dist_eq_norm] at hab
      have hd : 0 < ‖b - a‖ := by linarith
      refine ⟨a, ha, b, hb', b - a, norm_pos_iff.mp hd, ?_⟩
      intro x hx
      have h₁ := Metric.dist_le_diam_of_mem hb hx ha
      have h₂ := Metric.dist_le_diam_of_mem hb hx hb'
      rw [dist_eq_norm] at h₁ h₂
      have he : ⟪b - a, x - a⟫ + ⟪-(b - a), x - b⟫ = ‖b - a‖ ^ 2 := by
        rw [inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right,
          sub_sub_sub_cancel_left, real_inner_self_eq_norm_sq]
      change (1/3 : ℝ) * ‖b - a‖ * ‖x - a‖ ≤ ⟪b - a, x - a⟫ ∨
        (1/3 : ℝ) * ‖-(b - a)‖ * ‖x - b‖ ≤ ⟪-(b - a), x - b⟫
      rw [norm_neg]
      by_contra! hbad
      linarith [mul_lt_mul_of_pos_left hab hd, mul_le_mul_of_nonneg_left h₁ hd.le,
        mul_le_mul_of_nonneg_left h₂ hd.le, hbad.1, hbad.2]
    · obtain ⟨a, ha⟩ := hconn.nonempty
      obtain ⟨d, hd⟩ := exists_ne (0 : E n)
      refine ⟨a, ha, a, ha, d, hd, ?_⟩
      intro x hx
      rw [Set.not_nontrivial_iff.mp h hx ha]
      exact Or.inl (by simp [cone])
  · intro ho v hv d hd c hc hsub
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho v hv
    have hp : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let t := r / (2 * ‖d‖)
    have ht : 0 < t := by unfold t; positivity
    have hx : v - t • d ∈ X := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      unfold t
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have h := hsub hx
    change c * ‖d‖ * ‖v - t • d - v‖ ≤ ⟪d, v - t • d - v⟫ at h
    rw [sub_right_comm, sub_self, zero_sub, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    exact (not_lt_of_ge h) (lt_of_lt_of_le (neg_neg_of_pos (by positivity)) (by positivity))
