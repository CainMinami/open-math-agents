import OMAStatements.S_mo_391652_c2

open Set Metric Topology
open scoped NNReal

private theorem openImage {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {A : E ≃L[ℝ] F} {s : Set E} (hs : IsOpen s)
    {c : ℝ≥0} (h : ApproximatesLinearOn f (A : E →L[ℝ] F) s c)
    (hc : Subsingleton E ∨ c < ‖(A.symm : F →L[ℝ] E)‖₊⁻¹)
    (hb : ‖(A.symm : F →L[ℝ] E)‖ * (c : ℝ) ≤ 1/2) :
    IsOpen (f '' s) := by
  let B := (A.symm : F →L[ℝ] E)
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds ha)
  let t := closedBall a r
  have ht : a ∈ t := mem_closedBall_self hr.le
  have hn : (f '' t).Nonempty := ⟨f a, a, ht, rfl⟩
  have he := h.mono_set hrs
  have : CompleteSpace t := isClosed_closedBall.completeSpace_coe
  have hy0 : ∀ᶠ y in 𝓝 (f a), ‖B (y - f a)‖ < r/2 := by
    apply (show Continuous (fun y => ‖B (y - f a)‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds ?_)
    simpa using half_pos hr
  filter_upwards [hy0] with y hy
  have closed : IsClosed (f '' t) := by
    rw [← Set.range_domRestrict]
    exact (he.antilipschitz hc).isClosed_range he.lipschitz.uniformContinuous
  apply image_mono hrs
  rw [closed.mem_iff_infDist_zero hn]
  -- Every residual bounds twice the distance to the entire closed image.
  have lower : 2 * infDist y (f '' t) ≤ infDist y (f '' t) := by
    apply (le_infDist hn).2
    rintro _ ⟨x, hx, rfl⟩
    let z := x - B (f x - y)
    have hz : z ∈ t := by
      have idz : z - a = B (y - f a) - B (f x - f a - A (x - a)) := by
        simp only [z, B, map_sub, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply]
        abel
      have est : ‖B (f x - f a - A (x - a))‖ ≤ ‖x - a‖ / 2 := by
        calc
          _ ≤ ‖B‖ * ‖f x - f a - A (x - a)‖ := B.le_opNorm _
          _ ≤ ‖B‖ * ((c : ℝ) * ‖x - a‖) :=
            mul_le_mul_of_nonneg_left (he x hx a ht) (norm_nonneg _)
          _ ≤ _ := by
            rw [← mul_assoc]
            exact (mul_le_mul_of_nonneg_right hb (norm_nonneg (x - a))).trans_eq (by ring)
      have hxr : ‖x - a‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm, t] using hx
      rw [show t = closedBall a r from rfl, mem_closedBall, dist_eq_norm, idz]
      exact (norm_sub_le _ _).trans (by linarith)
    have eq : f z - f x - A (z - x) = f z - y := by
      rw [show z - x = -B (f x - y) by unfold z; abel, map_neg]
      simp only [B, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      abel
    have est := he z hz x hx
    change ‖f z - f x - A (z - x)‖ ≤ _ at est
    rw [eq, show z - x = -B (f x - y) by unfold z; abel, norm_neg] at est
    have hd : infDist y (f '' t) ≤ dist y (f z) := infDist_le_dist_of_mem ⟨z, hz, rfl⟩
    rw [dist_comm, dist_eq_norm] at hd ⊢
    have hh := est.trans (mul_le_mul_of_nonneg_left (B.le_opNorm (f x - y)) c.coe_nonneg)
    rw [← mul_assoc, mul_comm (c : ℝ) ‖B‖] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    linarith
  linarith [infDist_nonneg (x := y) (s := f '' t)]

theorem OMA.solution : type_of% @OMA.S_mo_391652_c2.main := by
  intro E F _ _ _ _ _ _ f a A hf hd
  obtain ⟨s, ha, hs, h⟩ := (hf.hasStrictFDerivAt' hd one_ne_zero).approximates_deriv_on_open_nhds
  have hc := A.subsingleton_or_nnnorm_symm_pos.imp id fun hp =>
    NNReal.half_lt_self (ne_of_gt (inv_pos.mpr hp))
  have ho : IsOpen (f '' s) := by
    apply openImage hs h hc
    simp only [NNReal.coe_div, NNReal.coe_inv, coe_nnnorm, NNReal.coe_ofNat]
    rw [← mul_div_assoc]
    by_cases hz : ‖(A.symm : F →L[ℝ] E)‖ = 0
    · rw [hz]; norm_num
    · rw [mul_inv_cancel₀ hz]
  let e : OpenPartialHomeomorph E F := {
    toPartialEquiv := h.toPartialEquiv hc
    open_source := hs
    open_target := ho
    continuousOn_toFun := h.continuousOn
    continuousOn_invFun := h.inverse_continuousOn hc }
  have he : a ∈ e.source := ha
  have ht := e.map_source he
  have hde : HasFDerivAt e (A : E →L[ℝ] F) (e.symm (e a)) := by
    rw [e.left_inv he]
    exact hd
  refine ⟨e, rfl, he, e.contDiffAt_symm ht hde ?_, e.hasFDerivAt_symm ht hde⟩
  change ContDiffAt ℝ 1 e (e.symm (e a))
  rw [e.left_inv he]
  exact hf
