import OMAStatements.S_mo_154227_c2

open OMA.S_mo_154227_c2 Module
open scoped RealInnerProductSpace
variable {n : ℕ}

private theorem forward {x : ℝ → E n} {f : ℝ → E n} {K t : ℝ}
    (h : ∀ s, HasDerivAt x (f s) s) (b : ∀ s, ‖f s‖ ≤ K * ‖x s‖)
    (ht : 0 ≤ t) : ‖x t‖ ≤ ‖x 0‖ * Real.exp (K * t) := by
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
  simpa only [gronwallBound_ε0, sub_zero] using
    norm_le_gronwallBound_of_norm_deriv_right_le (f' := f) (K := K) (ε := 0)
      hc.continuousOn (fun s _ => (h s).hasDerivWithinAt) (le_refl ‖x 0‖)
      (fun s _ => by simpa using b s) t (Set.right_mem_Icc.mpr ht)

private theorem maximum [NeZero n] (M : E n →L[ℝ] E n) :
    ∃ v : E n, ‖v‖ = 1 ∧ ‖M v‖ = ‖M‖ := by
  obtain ⟨v, hv, hm⟩ := (isCompact_sphere (0 : E n) 1).exists_isMaxOn
    (by
      obtain ⟨z, hz⟩ := exists_ne (0 : E n)
      exact ⟨‖z‖⁻¹ • z, by simpa using norm_smul_inv_norm (𝕜 := ℝ) hz⟩) M.continuous.norm.continuousOn
  have hv' : ‖v‖ = 1 := by simpa using hv
  refine ⟨v, hv', le_antisymm (by simpa [hv'] using M.le_opNorm v) ?_⟩
  exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun z hz =>
    hm (by simpa using hz : z ∈ Metric.sphere (0 : E n) 1)

private theorem spectrum_eq (A M : E n →L[ℝ] E n) (U : E n ≃ₗᵢ[ℝ] E n)
    (h : ∀ z, A z = U (M z)) :
    A.toLinearMap.singularValues = M.toLinearMap.singularValues := by
  have hg : (LinearMap.adjoint A.toLinearMap).comp A.toLinearMap =
      (LinearMap.adjoint M.toLinearMap).comp M.toLinearMap := by
    ext1 x
    apply ext_inner_right ℝ
    intro y
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      ContinuousLinearMap.coe_coe, h, U.inner_map_map]
  have he (P Q : E n →ₗ[ℝ] E n) (p : P.IsSymmetric) (q : Q.IsSymmetric) (e : P = Q) :
      p.eigenvalues rfl = q.eigenvalues rfl := by subst Q; rfl
  unfold LinearMap.singularValues
  simp only [he _ _ A.toLinearMap.isSymmetric_adjoint_comp_self
    M.toLinearMap.isSymmetric_adjoint_comp_self hg]

private theorem through (M : E n →L[ℝ] E n) (v : E n) :
    ∃ x, Trajectory M x ∧ x 0 = v := by
  refine ⟨fun t : ℝ => NormedSpace.exp (t • M) v, ?_, ?_⟩
  · intro t
    simpa using (hasDerivAt_exp_smul_const' M t).clm_apply (hasDerivAt_const t v)
  · have h : NormedSpace.exp ((0 : ℝ) • M) = 1 :=
      (congrArg NormedSpace.exp (zero_smul ℝ M)).trans NormedSpace.exp_zero
    exact congrArg (fun T : E n →L[ℝ] E n => T v) h

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_154227_c2.main := by
  intro n hn M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P B
    have hd (x : ℝ → E n) (hx : Trajectory M x) (t : ℝ) :
        HasDerivAt (P ∘ x) (P (M (x t))) t :=
      P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hx t)
    constructor
    · intro h z
      obtain ⟨x, hx, h0⟩ := through M (P.symm z)
      simpa [h0] using (h x hx 0).unique (hd x hx 0)
    · intro h x hx t
      rw [h, Function.comp_apply, P.symm_apply_apply]
      exact hd x hx t
  · intro w
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h y hy
      obtain ⟨v, rfl⟩ := hy
      obtain ⟨x, hx, h0⟩ := through M v
      have hc : (fun t => ⟪x t, w⟫) = fun _ : ℝ => ⟪x 0, w⟫ := funext (h x hx)
      have hd := (hx 0).inner ℝ (hasDerivAt_const (0 : ℝ) w)
      rw [hc] at hd
      simpa [h0] using hd.unique (hasDerivAt_const (0 : ℝ) ⟪x 0, w⟫)
    · intro h x hx t
      have hd (s : ℝ) : HasDerivAt (fun u => ⟪x u, w⟫) 0 s := by
        have hz : ⟪M (x s), w⟫ = 0 := h _ ⟨x s, rfl⟩
        simpa [hz] using (hx s).inner ℝ (hasDerivAt_const s w)
      exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0
  · rw [add_comm, Submodule.finrank_add_finrank_orthogonal]
    simp [E]
  · intro U V x hx t ht
    let A := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (M.comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    have b (s : ℝ) : ‖A (x s)‖ ≤ ‖M‖ * ‖x s‖ := by
      change ‖U (M (V.symm (x s)))‖ ≤ _
      rw [U.norm_map]
      simpa using M.le_opNorm (V.symm (x s))
    refine ⟨?_, forward hx b ht⟩
    have hr (s : ℝ) : HasDerivAt (fun u => x (t - u)) (-A (x (t - s))) s := by
      simpa [Function.comp_def, A] using
        (hx (t - s)).scomp s ((hasDerivAt_id' s).const_sub t)
    have hb (s : ℝ) : ‖-A (x (t - s))‖ ≤ ‖M‖ * ‖x (t - s)‖ := by
      rw [norm_neg]
      exact b _
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    simpa using forward hr hb ht
  · obtain ⟨v, hv, hm⟩ := maximum M
    refine ⟨v, hv, ?_⟩
    intro a ha
    have he : ‖M v‖ = ‖a • v‖ := by
      rw [hm, norm_smul, hv, mul_one]
      rcases ha with rfl | rfl <;> simp
    let U := Submodule.reflection (ℝ ∙ (M v - a • v))ᗮ
    let A := U.toContinuousLinearEquiv.toContinuousLinearMap.comp M
    have hA (z) : A z = U (M z) := rfl
    have hs := spectrum_eq A M U hA
    refine ⟨U, A, hA, hs, ?_, ?_⟩
    · rw [← LinearMap.card_support_singularValues, ← LinearMap.card_support_singularValues, hs]
    · have hvA : A v = a • v := by
        rw [hA]
        exact Submodule.reflection_sub he
      intro t
      rw [map_smul, hvA, smul_smul]
      simpa using (((hasDerivAt_id' t).const_mul a).exp.smul_const v)

