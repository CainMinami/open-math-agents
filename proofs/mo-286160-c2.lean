import OMAStatements.S_mo_286160_c2
open Filter Asymptotics MeasureTheory OMA.S_mo_286160_c2
open scoped Topology

private theorem exactField {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : E) :
    ∃ A : E → E →L[ℝ] E, ∀ z, A z (z - x) = f z - f x := by
  have h : ∀ z, ∃ T : E →L[ℝ] E, T (z - x) = f z - f x := by
    intro z
    by_cases e : z = x
    · exact ⟨0, by simp [e]⟩
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr e)
    obtain ⟨φ, _, hφ⟩ := exists_dual_vector ℝ (z - x) hn
    refine ⟨φ.smulRight (‖z - x‖⁻¹ • (f z - f x)), ?_⟩
    simp [ContinuousLinearMap.smulRight_apply, hφ, smul_smul, hn]
  choose A hA using h
  exact ⟨A, hA⟩

private theorem ofExact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : E} {A : E → E →L[ℝ] E}
    (h : ∀ᶠ z in 𝓝 x, A z (z - x) = f z - f x) : NewtonAt f A x := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [h] with z hz
  simp only [hz, sub_self, norm_zero]
  positivity

theorem OMA.solution : type_of% @OMA.S_mo_286160_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z _ _ _ _ _ _ f g A B x hf hg hd hb
    unfold NewtonAt at *
    have ht : Tendsto f (𝓝 x) (𝓝 (f x)) := by
      have h := hd.trans_tendsto (by simpa using
        (show Tendsto (fun z : X => z) (𝓝 x) (𝓝 x) from tendsto_id).sub_const x)
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using h.norm)
    obtain ⟨C, hC⟩ := hb
    let r := fun z => f z - f x - A z (z - x)
    have hB : (fun z => B (f z) (r z)) =O[𝓝 x] r := by
      refine isBigO_iff.mpr ⟨C, ?_⟩
      filter_upwards [ht.eventually hC] with z hz
      exact ((B (f z)).le_opNorm (r z)).trans
        (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
    apply (((hg.comp_tendsto ht).trans_isBigO hd).add
      (hB.trans_isLittleO hf)).congr' _ (EventuallyEq.refl _ _)
    filter_upwards with z
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, r, map_sub]
    abel
  · let f := fun t : ℝ => if t = 0 then (0 : ℝ) else 1
    let B := fun t : ℝ => if t = 1 then (0 : ℝ →L[ℝ] ℝ) else ContinuousLinearMap.id ℝ ℝ
    obtain ⟨A, hA⟩ := exactField f 0
    refine ⟨f, id, A, B, ofExact (Eventually.of_forall hA), ofExact ?_, ?_⟩
    · have he : f 0 ≠ 1 := by simp [f]
      filter_upwards [eventually_ne_nhds he] with z hz
      simp [B, hz]
    · intro h
      have he := isLittleO_iff.mp h (show (0 : ℝ) < 1 by norm_num)
      obtain ⟨z, ⟨hz, hs⟩, hn⟩ := ((he.and (Metric.ball_mem_nhds (0 : ℝ)
        (show (0 : ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
      have hn' : z ≠ 0 := hn
      simp [B, f, hn'] at hz
      exact (not_le_of_gt (by simpa [Metric.mem_ball, Real.dist_eq] using hs : |z| < 1)) hz
  · intro Ω _ μ
    let c := fun t : ℝ => max (-1) (min 1 t)
    have hc : Continuous c := by unfold c; fun_prop
    have hm (u : Lp ℝ 2 μ) : MemLp (fun w => c (u w)) 2 μ := by
      refine (Lp.memLp u).mono (hc.comp_aestronglyMeasurable (Lp.memLp u).1) ?_
      filter_upwards with w
      simp only [Real.norm_eq_abs, c, abs_le]
      have := le_abs_self (u w)
      have := neg_le_abs (u w)
      have := abs_nonneg (u w)
      grind
    let F := fun u => (hm u).toLp _
    refine ⟨F, fun u => (hm u).coeFn_toLp, ?_⟩
    intro u
    obtain ⟨A, hA⟩ := exactField F u
    exact ⟨A, ofExact (Eventually.of_forall hA)⟩
