import OMAStatements.S_mo_200752_c2

open MeasureTheory Metric Set TensorProduct
open scoped TensorProduct RealInnerProductSpace

namespace BallTrace

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]

private lemma invariant (R : U ≃ₗᵢ[ℝ] U) (g : U → ℝ) :
    (∫ z in ball (0 : U) 1, g (R z)) = ∫ z in ball (0 : U) 1, g z := by
  have h : R ⁻¹' ball (0 : U) 1 = ball (0 : U) 1 := by
    ext z
    simp
  simpa only [h] using R.measurePreserving.setIntegral_preimage_emb
    R.toHomeomorph.measurableEmbedding g (ball (0 : U) 1)

private lemma intBall {g : U → ℝ} (h : Continuous g) :
    IntegrableOn g (ball (0 : U) 1) :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall (0 : U) 1)).mono_set
    ball_subset_closedBall

private lemma radial [Nontrivial U] :
    (∫ z in ball (0 : U) 1, ‖z‖ ^ 2) =
    (Module.finrank ℝ U : ℝ) * volume.real (ball (0 : U) 1) /
      ((Module.finrank ℝ U : ℝ) + 2) := by
  let n := Module.finrank ℝ U
  have hn : 0 < n := Module.finrank_pos
  let g := (Iio (1 : ℝ)).indicator (fun r => r ^ 2)
  have hg : (fun z : U => g ‖z‖) =
      (ball (0 : U) 1).indicator (fun z => ‖z‖ ^ 2) := by
    ext z
    simp [g, Set.indicator]
  have hr : (fun r : ℝ => r ^ (n - 1) • g r) =
      (Iio (1 : ℝ)).indicator (fun r => r ^ (n + 1)) := by
    ext r
    by_cases h : r < 1
    · simp only [g, indicator_of_mem (mem_Iio.mpr h), smul_eq_mul, ← pow_add,
        show n - 1 + 2 = n + 1 by omega]
    · simp [g, indicator, h]
  rw [← integral_indicator measurableSet_ball, ← hg, integral_fun_norm_addHaar volume g,
    hr, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
  simp [n, smul_eq_mul, nsmul_eq_mul]
  ring

private lemma moment {e : U} (he : ‖e‖ = 1) :
    (∫ z in ball (0 : U) 1, ⟪e, z⟫ ^ 2) =
      volume.real (ball (0 : U) 1) / ((Module.finrank ℝ U : ℝ) + 2) := by
  have : Nontrivial U := ⟨e, 0, by intro h; simp [h] at he⟩
  let b := stdOrthonormalBasis ℝ U
  have same (i : Fin (Module.finrank ℝ U)) :
      (∫ z in ball (0 : U) 1, ⟪b i, z⟫ ^ 2) =
        ∫ z in ball (0 : U) 1, ⟪e, z⟫ ^ 2 := by
    let R := (ℝ ∙ (e - b i))ᗮ.reflection
    have hR : R e = b i := Submodule.reflection_sub (he.trans (b.orthonormal.1 i).symm)
    rw [← invariant R (fun z => ⟪b i, z⟫ ^ 2)]
    simp only [← hR, R.inner_map_map]
  have hs (z : U) : ‖z‖ ^ 2 = ∑ i, ⟪b i, z⟫ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right z).symm
  have h := radial (U := U)
  simp_rw [hs] at h
  rw [integral_finsetSum _ (fun i _ => intBall (by fun_prop))] at h
  simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply mul_left_cancel₀ (show (Module.finrank ℝ U : ℝ) ≠ 0 by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := U)).ne')
  rw [h, mul_div_assoc]

private lemma mixed (T : U →ₗ[ℝ] U) {e : U} (he : ‖e‖ = 1) :
    (∫ z in ball (0 : U) 1, ⟪T z, e⟫ * ⟪e, z⟫) =
      ⟪T e, e⟫ * (volume.real (ball (0 : U) 1) / ((Module.finrank ℝ U : ℝ) + 2)) := by
  let R := (ℝ ∙ e).reflection
  let g := fun z => ⟪T z, e⟫ * ⟪e, z⟫
  have hR : R e = e :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self e)
  have hg (z : U) : g z + g (R z) = (2 * ⟪T e, e⟫) * ⟪e, z⟫ ^ 2 := by
    have hz : ⟪e, R z⟫ = ⟪e, z⟫ := by
      simpa only [hR] using R.inner_map_map e z
    dsimp only [g]
    rw [hz]
    simp only [R, Submodule.reflection_singleton_apply, he, RCLike.ofReal_one, one_pow, div_one,
      two_smul, map_sub, map_add, map_smul, inner_add_left, inner_sub_left, real_inner_smul_left]
    ring
  have hc : Continuous g := by
    have := T.continuous_of_finiteDimensional
    unfold g
    fun_prop
  have h := integral_add (intBall hc) (intBall (hc.comp R.continuous))
  simp only [Function.comp_apply, hg, integral_const_mul, moment he, invariant R g] at h
  unfold g at h
  linarith

lemma traceBall (T : U →ₗ[ℝ] U) :
    LinearMap.trace ℝ U T = ((Module.finrank ℝ U : ℝ) + 2) *
      ⨍ z in ball (0 : U) 1, ⟪T z, z⟫ := by
  let b := stdOrthonormalBasis ℝ U
  have ht : LinearMap.trace ℝ U T = ∑ i, ⟪T (b i), b i⟫ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
      b.repr_apply_apply, b.coe_toBasis, real_inner_comm]
  have hs (z : U) : ⟪T z, z⟫ = ∑ i, ⟪T z, b i⟫ * ⟪b i, z⟫ :=
    (b.sum_inner_mul_inner _ _).symm
  have hv : volume.real (ball (0 : U) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
      measure_ball_lt_top.ne).ne'
  have hn : (Module.finrank ℝ U : ℝ) + 2 ≠ 0 := by positivity
  have hc := T.continuous_of_finiteDimensional
  rw [setAverage_eq, smul_eq_mul]
  simp_rw [hs]
  rw [integral_finsetSum _ (fun i _ => intBall (by fun_prop))]
  simp_rw [fun i => mixed T (b.orthonormal.1 i)]
  rw [← Finset.sum_mul, ← ht]
  field_simp

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

noncomputable def slice (y : Y) : Y ⊗[ℝ] U →ₗ[ℝ] U :=
  (TensorProduct.lid ℝ U).toLinearMap.comp
    (TensorProduct.map (innerₗ Y y) LinearMap.id)

omit [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] in
lemma slice_inner (y : Y) (z : U) (w : Y ⊗[ℝ] U) :
    ⟪slice y w, z⟫ = ⟪w, y ⊗ₜ[ℝ] z⟫ := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, inner_add_left, ha, hb]
  | tmul a u =>
    simp only [slice, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, lid_tmul, real_inner_smul_left, inner_tmul]
    change ⟪y, a⟫ * ⟪u, z⟫ = _
    rw [real_inner_comm y a]

omit [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] in
lemma slice_coord (y : Y) (l : U →ₗ[ℝ] ℝ) (w : Y ⊗[ℝ] U) :
    ⟪(TensorProduct.rid ℝ Y) (TensorProduct.map LinearMap.id l w), y⟫ =
      l (slice y w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, inner_add_left, ha, hb]
  | tmul a u =>
    simp only [slice, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, lid_tmul, rid_tmul, real_inner_smul_left, map_smul, smul_eq_mul]
    change l u * ⟪a, y⟫ = ⟪y, a⟫ * l u
    rw [real_inner_comm y a, mul_comm]

end BallTrace

open BallTrace

theorem OMA.solution : type_of% @OMA.S_mo_200752_c2.main := by
  classical
  intro X Y U _ _ _ _ _ _ _ _ _ _ _ f ι _ b x y
  let T := (slice y).comp (f.comp (TensorProduct.mk ℝ X U x))
  have h (z : U) : ⟪T z, z⟫ = ⟪f (x ⊗ₜ[ℝ] z), y ⊗ₜ[ℝ] z⟫ :=
    slice_inner y z _
  have ht := traceBall T
  simp_rw [h] at ht
  rw [← ht, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [slice_coord, Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl
