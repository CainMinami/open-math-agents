import OMAStatements.S_mo_181934_c2

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace
namespace OMA.S_mo_181934_c2

private def layer (n : ℕ) (x : ℝ) := (x ^ (n+1) - 1) / (n + 1 : ℝ)

private lemma layer_deriv (n : ℕ) : deriv (layer n) = fun x => x ^ n := by
  funext x
  have h := ((((hasDerivAt_id' x).pow (n+1)).sub_const (1 : ℝ)).div_const
    (n + 1 : ℝ)).deriv
  refine h.trans ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
  field_simp

private lemma layer_mem (n : ℕ) : MemLp (deriv (layer n)) 2 μ := by
  rw [layer_deriv]
  have hc : Continuous (fun x : ℝ => x ^ n) := by fun_prop
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  exact ((hc.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self

private lemma layer_sq (n : ℕ) :
    ‖(liftSmooth (layer n) (layer_mem n)).2‖ ^ 2 = 1 / (↑(n+n) + 1 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    _ = ∫ x : ℝ, x ^ (n+n) ∂μ := by
      apply integral_congr_ae
      filter_upwards [(layer_mem n).coeFn_toLp] with x hx
      simp only [liftSmooth, hx]
      simp only [layer_deriv, Real.inner_apply, pow_add]
    _ = _ := by
      unfold μ
      rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_pow]
      simp

private lemma layer_limit :
    Tendsto (fun n => liftSmooth (layer n) (layer_mem n)) atTop (𝓝 0) := by
  have ha : Tendsto (fun n => (liftSmooth (layer n) (layer_mem n)).1) atTop (𝓝 0) := by
    simp [liftSmooth, layer]
  refine ha.prodMk_nhds ?_
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht : Tendsto (fun n : ℕ => n+n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
    have hs := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht
    simpa only [Function.comp_def, ← layer_sq, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_zero] using! hs.sqrt

end OMA.S_mo_181934_c2

open OMA.S_mo_181934_c2

theorem OMA.solution : type_of% @OMA.S_mo_181934_c2.main := by
  constructor
  · intro u
    let L : H1 →L[ℝ] ℝ := -((innerSL ℝ u.2).comp (ContinuousLinearMap.snd ℝ ℝ _))
    let T : H1 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
    refine ⟨L, L + T, ?_, ?_, ?_, ?_⟩
    · intro φ _ _ _ h
      rfl
    · intro φ _ _ hs h
      have hz : φ 1 = 0 := image_eq_zero_of_notMem_tsupport (fun hx =>
        (lt_irrefl (1:ℝ)) (hs hx).2)
      change -⟪u.2, (liftSmooth φ h).2⟫_ℝ + φ 1 = _
      rw [hz, add_zero]
    · intro v
      exact neg_add_cancel _
    · intro v
      change -⟪u.2, v.2⟫_ℝ + v.1 + ⟪u.2, v.2⟫_ℝ = v.1
      ring
  · rintro ⟨N, hN, h⟩
    have hz : N 0 = 0 := by
      have hm : MemLp (deriv (fun _ : ℝ => (0:ℝ))) 2 μ := by
        simp
      have hv : liftSmooth _ hm = 0 := by
        refine Prod.ext rfl ?_
        apply Lp.ext
        filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with x hx hx0
        exact hx.trans ((by simp : deriv (fun _ : ℝ => (0:ℝ)) x = 0).trans hx0.symm)
      have hh := h _ contDiff_const hm
      rw [hv] at hh
      simpa using hh
    have he (n : ℕ) : N (liftSmooth (layer n) (layer_mem n)) = 1 := by
      rw [h _ (by unfold layer; fun_prop) _, layer_deriv]
      exact one_pow n
    have ht := (hN.tendsto 0).comp layer_limit
    simp only [Function.comp_def, he, hz] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
