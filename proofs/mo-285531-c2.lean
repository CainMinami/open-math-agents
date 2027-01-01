import OMAStatements.S_mo_285531_c2

open Filter Topology

private theorem moving_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → E →L[ℝ] E) (hc : Continuous (fun p : ℝ × E => T p.1 p.2))
    {x : ℝ → E} {b c : E} {t : ℝ} (hx : HasDerivAt x b t)
    (ht : HasDerivAt (fun r => T r (x t)) c t) :
    HasDerivAt (fun r => T r (x r)) (T t b + c) t := by
  rw [hasDerivAt_iff_tendsto_slope] at *
  have hi : Tendsto (fun r : ℝ => r) (𝓝[≠] t) (𝓝 t) := nhdsWithin_le_nhds
  have hh := ((hc.tendsto (t,b)).comp (hi.prodMk_nhds hx)).add ht
  refine hh.congr' (Eventually.of_forall fun r => ?_)
  simp only [Function.comp_apply, slope_def_module, map_smul, map_sub, ← smul_add]
  rw [sub_add_sub_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_285531_c2.main := by
  intro D V H _ _ _ _ _ _ _ _ _ i j Δ _ _ S h0 hmul hc hgen g u v a hg hu hv ha
  intro w
  let X := fun t => (i (w t), j (v t))
  let Y := fun t => S (-t) (X t)
  let F := fun t => S (-t) (-(g t • i (u t)), (0 : H))
  have hgu : Continuous (fun t => g t • u t) := hg.smul hu
  have hF : Continuous F :=
    hc.comp (continuous_id.neg.prodMk
      ((hg.smul (i.continuous.comp hu)).neg.prodMk continuous_const))
  have hY0 : Y 0 = (i (u 0), j (v 0)) := by
    simp [Y, X, w, h0]
  have hΔ (t : ℝ) : Δ (w t) = Δ (u t) - ∫ s in (0 : ℝ)..t, g s • Δ (u s) := by
    dsimp [w]
    rw [map_sub, ← Δ.intervalIntegral_comp_comm (hgu.intervalIntegrable 0 t)]
    simp only [map_smul]
  have hY (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt Y (S (-t) (-(g t • i (u t)), a t - Δ (w t))) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hgu.intervalIntegrable 0 t) (hgu.stronglyMeasurableAtFilter _ _) hgu.continuousAt
    have hw : HasDerivAt (fun s => i (w s)) (v t - g t • i (u t)) t := by
      simpa only [w, map_sub, map_smul, Function.comp_def, Pi.sub_def] using
        (hv t ht).sub (i.hasFDerivAt.comp_hasDerivAt t hi)
    have hx : HasDerivAt X (v t - g t • i (u t), a t) t :=
      hw.prodMk (ha t ht)
    have hs : HasDerivAt (fun r => S (-r) (X t)) (-(S (-t) (v t, Δ (w t)))) t := by
      simpa only [Function.comp_def, neg_one_smul, id_eq, X] using
        (hgen (w t) (v t) (-t)).scomp t (hasDerivAt_id' t).neg
    have hm := moving_deriv (fun r => S (-r))
      (hc.comp (continuous_fst.neg.prodMk continuous_snd)) hx hs
    rw [← sub_eq_add_neg, ← map_sub] at hm
    simpa only [Prod.mk_sub_mk, sub_right_comm (v t), sub_self, zero_sub] using hm
  change _ ↔ ∀ t ≥ 0, Y t = (i (u 0), j (v 0)) + ∫ s in (0 : ℝ)..t, F s
  constructor
  · intro he t ht
    have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt Y (F s) s := by
      rw [Set.uIcc_of_le ht]
      intro s hs
      have hz : a s - Δ (w s) = 0 := by
        rw [hΔ, sub_sub_eq_add_sub, add_sub_right_comm]
        exact he s hs.1
      simpa only [hz, F] using hY s hs.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hF.intervalIntegrable 0 t), hY0]
    abel
  · intro he t ht
    have hi := (intervalIntegral.integral_hasDerivAt_right
      (hF.intervalIntegrable 0 t) (hF.stronglyMeasurableAtFilter _ _)
      hF.continuousAt).const_add (i (u 0), j (v 0))
    have hd : HasDerivWithinAt Y (F t) (Set.Ici t) t :=
      hi.hasDerivWithinAt.congr (fun s hs => he s (ht.trans hs)) (he t ht)
    have eq := ((hY t ht).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
      (hd.derivWithin (uniqueDiffWithinAt_Ici t))
    have hz := congrArg (S t) eq
    simp only [F, ← hmul, add_neg_cancel, h0, Prod.mk.injEq, true_and] at hz
    rw [hΔ] at hz
    linear_combination (norm := abel) hz
