import OMAStatements.S_mo_310304_c2
open MeasureTheory Filter Topology OMA.S_mo_310304_c2
theorem OMA.solution : type_of% @OMA.S_mo_310304_c2.main := by
  let : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩
  let : ENNReal.HolderTriple 4 4 2 := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  intro Ω _ hb _ _ J hJ f C hC hf hgrowth
  let : IsFiniteMeasure (μ Ω) := ⟨by
    rw [μ, Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  have hu (u : H1 Ω) : MemLp u.val.1 4 (μ Ω) :=
    (Lp.memLp (J u)).ae_eq (hJ u)
  have hF (u : H1 Ω) : MemLp (f ∘ u.val.1) 2 (μ Ω) := by
    have hs : MemLp (⇑u.val.1 * ⇑u.val.1) 2 (μ Ω) := (hu u).mul (hu u)
    refine (((memLp_const (1 : ℝ)).add hs).const_mul C).mono
      (hf.comp_aemeasurable (hu u).aemeasurable).aestronglyMeasurable ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs, Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    exact (hgrowth _).trans (le_abs_self _)
  let F := fun u => (hF u).toLp _
  have hFe (u : H1 Ω) : ⇑(F u) =ᵐ[μ Ω] f ∘ u.val.1 := (hF u).coeFn_toLp
  refine ⟨F, hFe, ?_⟩
  intro g hg hlin ht u
  have hG : MemLp (g ∘ u.val.1) 4 (μ Ω) := by
    refine (((memLp_const (1 : ℝ)).add (hu u).norm).const_mul C).mono
      (hg.comp_aemeasurable (hu u).aemeasurable).aestronglyMeasurable ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs, Function.comp_apply, Pi.add_apply]
    exact (hlin _).trans (le_abs_self _)
  let G := hG.toLp _
  let L : H1 Ω →ₗ[ℝ] Lp ℝ 2 (μ Ω) :=
    { toFun := fun v => G • J v
      map_add' := by intros; rw [map_add, Lp.add_smul]
      map_smul' := by intros; rw [map_smul, ← Lp.smul_comm]; rfl }
  let D := L.mkContinuous (‖G‖ * ‖J‖) (fun v =>
    (Lp.norm_smul_le G (J v)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (J.le_opNorm v) (norm_nonneg _)))
  have hD (v : H1 Ω) : ⇑(D v) =ᵐ[μ Ω] fun x => g (u.val.1 x) * v.val.1 x := by
    refine (Lp.coeFn_lpSMul G (J v)).trans ?_
    filter_upwards [hG.coeFn_toLp, hJ v] with x hx hy
    change G x * J v x = _
    rw [hy]; exact congrArg (· * v.val.1 x) hx
  refine ⟨D, ?_, hD⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have small : ∀ᶠ v : H1 Ω in 𝓝 0, C * ‖J‖ * ‖J v‖ < ε :=
    (show Continuous (fun v => C * ‖J‖ * ‖J v‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [small] with v hv
  calc
    ‖F (u + v) - F u - D v‖ ≤ C * ‖(J v • J v : Lp ℝ 2 (μ Ω))‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (F (u+v) - F u) (D v), Lp.coeFn_sub (F (u+v)) (F u),
        hFe (u+v), hFe u, hD v, Lp.coeFn_lpSMul (r := 2) (J v) (J v), hJ v,
        Lp.coeFn_add u.val.1 v.val.1] with x a b c d e k l m
      change (u+v).val.1 x = u.val.1 x + v.val.1 x at m
      simp only [a, Pi.sub_apply, b, c, d, Function.comp_apply, m, e, k,
        Pi.mul_apply, smul_eq_mul, l, Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg (v.val.1 x))]
      exact ht _ _
    _ ≤ C * (‖J v‖ * ‖J v‖) := mul_le_mul_of_nonneg_left (Lp.norm_smul_le _ _) hC
    _ ≤ C * (‖J v‖ * (‖J‖ * ‖v‖)) := by gcongr; exact J.le_opNorm v
    _ = C * ‖J‖ * ‖J v‖ * ‖v‖ := by ring
    _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)
