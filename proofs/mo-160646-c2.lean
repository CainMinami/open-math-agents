import OMAStatements.S_mo_160646_c2

open Filter FormalMultilinearSeries OMA.S_mo_160646_c2
open scoped Topology NNReal

private theorem expansion (s : ℂ) :
    HasFPowerSeriesAt (polylog s) (ofScalars ℂ (coeffLi s)) 0 := by
  let p := ofScalars ℂ (coeffLi s)
  let r : ℝ≥0 := 1 / 2
  have hr : ‖(r : ℝ)‖ < 1 := by norm_num [r]
  obtain ⟨k, hk⟩ := exists_nat_gt (-s).re
  have h : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable
    apply Summable.of_nonneg_of_le (fun n => by positivity) _
      (summable_pow_mul_geometric_of_norm_lt_one k hr)
    intro n
    dsimp [p]
    rw [ofScalars_norm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases hn : n = 0
    · simp [coeffLi, hn]
    rw [coeffLi, if_neg hn, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) hk.le
  exact ⟨_, p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num [r]) h)⟩

theorem OMA.solution : type_of% @OMA.S_mo_160646_c2.main := by
  intro s
  let i := ContinuousLinearEquiv.refl ℂ ℂ
  have h := expansion s
  have h0 : polylog s 0 = 0 := by simp [polylog, coeffLi]
  have h1 : ofScalars ℂ (coeffLi s) 1 =
      (continuousMultilinearCurryFin1 ℂ ℂ ℂ).symm (i : ℂ →L[ℂ] ℂ) := by
    ext
    simp [ofScalars, coeffLi, i]
  have hd : HasStrictFDerivAt (polylog s) (i : ℂ →L[ℂ] ℂ) 0 := by
    simpa only [h1, LinearIsometryEquiv.apply_symm_apply] using h.hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph (polylog s)
  have he : (0 : ℂ) ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hg : HasFPowerSeriesAt e.symm (reverted s) 0 := by
    have hh : HasFPowerSeriesAt e.symm (reverted s) (polylog s 0) :=
      e.hasFPowerSeriesAt_symm he h h1
    rwa [h0] at hh
  have eq : ∀ᶠ w in 𝓝 (0 : ℂ), invLi s w = e.symm w := by
    filter_upwards [hg.eventually_hasSum] with w hw
    rw [zero_add] at hw
    exact hw.tsum_eq
  refine ⟨⟨_, (reverted s).hasFPowerSeriesOnBall hg.radius_pos⟩, ?_, ?_⟩
  · have ht : Tendsto (polylog s) (𝓝 0) (𝓝 0) := by simpa only [h0] using h.continuousAt.tendsto
    filter_upwards [ht.eventually eq, e.open_source.mem_nhds he] with z hz hz'
    rw [hz]
    exact e.left_inv hz'
  · have ht : (0 : ℂ) ∈ e.target := h0 ▸ (show polylog s 0 ∈ e.target from e.map_source he)
    filter_upwards [eq, e.open_target.mem_nhds ht] with w hw hw'
    rw [hw]
    exact e.right_inv hw'
