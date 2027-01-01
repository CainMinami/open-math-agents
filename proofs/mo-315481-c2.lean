import OMAStatements.S_mo_315481_c2

open MeasureTheory OMA.S_mo_315481_c2
open scoped RealInnerProductSpace

private theorem represent {V H : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : V →ₗ[ℝ] H) (b : V →ₗ[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ v, |b v| ≤ M * ‖A v‖) :
    ∃ x : H, ‖x‖ ≤ M ∧ ∀ v, b v = ⟪x, A v⟫ := by
  obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have secA (y : LinearMap.range A) : A (s y) = y.val :=
    congrArg Subtype.val (show A.rangeRestrict (s y) = y from LinearMap.congr_fun hs y)
  have bound (y : LinearMap.range A) : ‖(b.comp s) y‖ ≤ M * ‖y‖ := by
    change ‖b (s y)‖ ≤ M * ‖y.val‖
    rw [Real.norm_eq_abs, ← secA y]
    exact h _
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq (LinearMap.range A)
    ((b.comp s).mkContinuous M bound)
  obtain ⟨x, hx⟩ := (InnerProductSpace.toDual ℝ H).surjective g
  refine ⟨x, ?_, fun v => ?_⟩
  · rw [← (InnerProductSpace.toDual ℝ H).norm_map x, hx, hn]
    exact (b.comp s).mkContinuous_norm_le hM bound
  · rw [← InnerProductSpace.toDual_apply_apply, hx]
    have hz := h (v - s (A.rangeRestrict v))
    rw [map_sub, map_sub, secA, show (A.rangeRestrict v).val = A v from rfl, sub_self,
      norm_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at hz
    exact hz.trans (hg (A.rangeRestrict v)).symm

private theorem traceInt (c : Curve) (t : T) (φ : C(S, ℝ)) :
    Integrable (fun u => φ ((c.frame t).point u)) arc := by
  have hc : Continuous (fun u => φ ((c.frame t).point u)) :=
    φ.continuous.comp (c.joint.comp (continuous_const.prodMk continuous_id))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private noncomputable def traceLinear (c : Curve) : C(S, ℝ) →ₗ[ℝ] C(T, ℝ) where
  toFun := traceF c
  map_add' φ ψ := by
    ext t
    exact integral_add (traceInt c t φ) (traceInt c t ψ)
  map_smul' a φ := by
    ext t
    exact integral_const_mul a (fun u => φ ((c.frame t).point u))

private theorem curve_inner (c : Curve) (ρ : Density) (φ : C(S, ℝ)) :
    curveFunk c ρ φ = ⟪ρ, ContinuousMap.toLp 2 arc ℝ (traceF c φ)⟫ := by
  rw [curveFunk, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) arc (traceF c φ)] with t ht
  rw [Real.inner_apply, ht]

theorem OMA.solution : type_of% @OMA.S_mo_315481_c2.main := by
  intro c f hf M hM
  constructor
  · intro h
    have hi (φ : C(S, ℝ)) : Integrable (fun n => φ n * f n) area :=
      hf.bdd_mul φ.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun n => φ.norm_coe_le_norm n)
    let b : C(S, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun φ => ∫ n, φ n * f n ∂area
        map_add' := by
          intro φ ψ
          simp only [ContinuousMap.add_apply, add_mul]
          exact integral_add (hi φ) (hi ψ)
        map_smul' := by
          intro a φ
          simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul,
            mul_assoc, integral_const_mul] }
    let A := (ContinuousMap.toLp 2 arc ℝ (E := ℝ)).toLinearMap.comp (traceLinear c)
    obtain ⟨ρ, hρ, hr⟩ := represent A b M hM h
    refine ⟨ρ, hρ, fun φ => ?_⟩
    rw [curve_inner]
    exact hr φ
  · rintro ⟨ρ, hρ, hr⟩ φ
    rw [hr φ, curve_inner]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))
