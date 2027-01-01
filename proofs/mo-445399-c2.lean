import OMAStatements.S_mo_445399_c2

open MeasureTheory Filter AddCircle
open scoped Topology RealInnerProductSpace NNReal

private abbrev T := AddCircle (1 : ℝ)

private theorem avg {n : ℤ} (hn : n ≠ 0) :
    (∫ t : T, fourier n t ∂haarAddCircle) = 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  simpa only [fourierCoeff, neg_zero, fourier_zero, one_smul,
    Pi.single_eq_of_ne (Ne.symm hn)] using h

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {p : X → T}

private theorem integ (hp : Continuous p) (f : C(T, ℂ)) :
    Integrable (fun x => f (p x)) μ :=
  (integrable_const ‖f‖).mono' (f.continuous.comp hp).aestronglyMeasurable
    (Eventually.of_forall fun x => f.norm_coe_le_norm (p x))

private theorem lip (hp : Continuous p) :
    LipschitzWith (μ Set.univ).toNNReal (fun f : C(T, ℂ) => ∫ x, f (p x) ∂μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, ← integral_sub (integ μ hp f) (integ μ hp g), dist_eq_norm, mul_comm]
  exact norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun x => (f - g).norm_coe_le_norm (p x))

theorem OMA.solution : type_of% @OMA.S_mo_445399_c2.main := by
  intro d μ hμ
  let E := EuclideanSpace ℝ (Fin d)
  let P : E → E → T := fun ξ x => (⟪ξ, x⟫ : T)
  have hp (ξ : E) : Continuous (P ξ) := by
    unfold P
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.inner continuous_id)
  let F (ξ : E) (f : C(T, ℂ)) := ∫ x, f (P ξ x) ∂μ
  let A (f : C(T, ℂ)) := μ.real Set.univ • ∫ t, f t ∂haarAddCircle
  have mode (n : ℤ) (ξ : E) : F ξ (fourier n) =
      ∫ x, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (⟪(n : ℝ) • ξ, x⟫ : ℂ)) ∂μ := by
    unfold F P
    apply integral_congr_ae
    filter_upwards with x
    rw [fourier_coe_apply, real_inner_smul_left]
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_one, div_one, mul_assoc]
  constructor
  · intro h f
    change Tendsto (fun ξ => F ξ f) (cocompact E) (𝓝 (A f))
    have he := LipschitzWith.uniformEquicontinuous F (μ Set.univ).toNNReal
      (fun ξ => lip μ (hp ξ))
    have ha : Continuous A :=
      (continuous_const (y := μ.real Set.univ)).smul (lip (haarAddCircle : Measure T) continuous_id).continuous
    let S := Submodule.span ℂ (Set.range (@fourier 1))
    apply (he.equicontinuous f).tendsto_of_mem_closure (s := (S : Set C(T, ℂ)))
      ha.continuousWithinAt
    · intro g hg
      change g ∈ Submodule.span ℂ (Set.range (@fourier 1)) at hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨n, rfl⟩ := hg
        by_cases hn : n = 0
        · subst n
          simp only [F, A, fourier_zero, integral_const, probReal_univ, one_smul]
          exact tendsto_const_nhds
        · have ht : Tendsto (fun ξ : E => (n : ℝ) • ξ) (cocompact E) (cocompact E) :=
            (Homeomorph.smulOfNeZero (n : ℝ) (by exact_mod_cast hn)).toCocompactMap.cocompact_tendsto'
          simp only [mode, A, avg hn, smul_zero]
          exact h.comp ht
      | zero =>
        simp only [F, A, ContinuousMap.zero_apply, integral_zero, smul_zero]
        exact tendsto_const_nhds
      | add g k _ _ hg hk =>
        simpa only [F, A, ContinuousMap.add_apply, integral_add (integ μ (hp _) g)
          (integ μ (hp _) k), integral_add (g.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (k.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)), smul_add] using hg.add hk
      | smul a g _ hg =>
        simpa only [F, A, ContinuousMap.smul_apply, integral_smul, smul_comm a (μ.real Set.univ)]
          using hg.const_smul a
    · change f ∈ S.topologicalClosure
      unfold S
      rw [span_fourier_closure_eq_top]
      exact Submodule.mem_top
  · intro h
    have ht : Tendsto (fun ξ => F ξ (fourier 1)) (cocompact E) (𝓝 (A (fourier 1))) :=
      h (fourier 1)
    simpa only [mode, Int.cast_one, one_smul, A, avg (one_ne_zero : (1 : ℤ) ≠ 0),
      smul_zero] using ht

