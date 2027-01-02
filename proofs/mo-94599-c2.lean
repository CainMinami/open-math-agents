import OMAStatements.S_mo_94599_c2

open Set Real OMA.S_mo_94599_c2
open scoped ContDiff Laplacian

private lemma sine_equation (a x : ℝ) :
    -(Δ (fun t : ℝ => a * sin t)) x = a * sin x := by
  have hd : deriv (fun t : ℝ => a * sin t) = fun t => a * cos t := by
    funext t
    exact ((Real.hasDerivAt_sin t).const_mul a).deriv
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
    iteratedDeriv_one, hd, ((Real.hasDerivAt_cos x).const_mul a).deriv, mul_neg, neg_neg]

private lemma sine_solutions (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Solves (Ioo 0 π) (fun u _ => u) (fun _ v => v)
      (fun x => a * sin x) (fun x => b * sin x) := by
  have smooth (c : ℝ) : ContDiff ℝ ∞ (fun x : ℝ => c * sin x) :=
    contDiff_const.mul Real.contDiff_sin
  refine ⟨(smooth a).contDiffOn, (smooth b).contDiffOn,
    (smooth a).continuous.continuousOn, (smooth b).continuous.continuousOn, ?_, ?_⟩
  · intro x hx
    rw [frontier_Ioo Real.pi_pos] at hx
    rcases hx with rfl | hx
    · simp
    · rw [mem_singleton_iff] at hx
      simp [hx]
  · intro x hx
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    exact ⟨mul_pos ha hs, mul_pos hb hs, sine_equation a x, sine_equation b x⟩

theorem OMA.solution : type_of% @OMA.S_mo_94599_c2.main := by
  constructor
  · intro E _ _ _ _ Ω F G hΩ u v hs C hC
    obtain ⟨_, _, hu, hv, hb, hp⟩ := hs
    have hc : ContinuousOn (fun x => max (u x) (C - v x)) (closure Ω) :=
      hu.sup (continuousOn_const.sub hv)
    have hpos : ∀ x ∈ closure Ω, 0 < max (u x) (C - v x) := by
      intro x hx
      by_cases hi : x ∈ Ω
      · exact lt_of_lt_of_le (hp x hi).1 (le_max_left _ _)
      · have hf : x ∈ frontier Ω := ⟨hx, fun h => hi (interior_subset h)⟩
        exact lt_of_lt_of_le (sub_pos.mpr ((hb x hf).2.trans_lt hC)) (le_max_right _ _)
    obtain ⟨ε, hε, hmin⟩ := hΩ.2.2.isCompact_closure.exists_forall_le' hc hpos
    refine ⟨ε, hε, ?_⟩
    intro x hx huε
    by_contra! hgt
    exact (hmin x (subset_closure hx)).not_gt
      (max_lt huε (lt_trans (sub_neg.mpr hgt) hε))
  · intro h
    have hΩ : Domain (Ioo 0 π) :=
      ⟨isOpen_Ioo, isConnected_Ioo Real.pi_pos, Metric.isBounded_Ioo _ _⟩
    obtain ⟨C, ε, hC, hε, hbound⟩ :=
      h ℝ (Ioo 0 π) (fun u _ => u) (fun _ v => v) hΩ
    have hs := sine_solutions (ε / 2) (C + 1) (half_pos hε) (by positivity)
    have hm : π / 2 ∈ Ioo 0 π := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    have hle := hbound _ _ hs (π / 2) hm (by
      rw [Real.sin_pi_div_two, mul_one]
      exact half_lt_self hε)
    rw [Real.sin_pi_div_two, mul_one] at hle
    exact (lt_add_one C).not_ge hle
