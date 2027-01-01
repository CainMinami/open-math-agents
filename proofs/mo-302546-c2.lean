import OMAStatements.S_mo_302546_c2

open MeasureTheory Filter OMA.S_mo_302546_c2
open scoped Topology ENNReal ContDiff

private theorem liftLimit {D E F : Type} [MeasurableSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure D} {p : ℝ≥0∞} (L : E →L[ℝ] F) {v : ℕ → D → E} {u : D → E}
    (h : Tendsto (fun n => eLpNorm (v n - u) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (L ∘ v n - L ∘ u) p μ) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖L‖) h
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ p)
  exact ae_of_all _ fun x => by
    simp only [Pi.sub_apply, Function.comp_apply, ← map_sub]
    exact L.le_opNorm _

theorem OMA.solution : type_of% @OMA.S_mo_302546_c2.main := by
  intro d m _ A hA
  obtain ⟨R, hR⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hA)
  let B : X d →L[ℝ] X m := R.toContinuousLinearMap
  have right (x : X d) : A (B x) = x := DFunLike.congr_fun hR x
  let K := ENNReal.ofReal ‖B‖ + 1
  refine ⟨K, by unfold K; positivity, by unfold K; finiteness, ?_⟩
  intro Ω _ _ p C _ _ _ _ bog f hf hz
  obtain ⟨u, G, ⟨hu, hG, v, hv, hvu, hvG⟩, heq, hb⟩ := bog f hf hz
  let T := ContinuousLinearMap.compL ℝ (X d) (X d) (X m) B
  refine ⟨B ∘ u, T ∘ G, ⟨hu.continuousLinearMap_comp B, hG.continuousLinearMap_comp T,
    fun n => B ∘ v n, ?_, liftLimit B hvu, ?_⟩, ?_, ?_⟩
  · intro n
    obtain ⟨hs, hc, ho⟩ := hv n
    exact ⟨B.contDiff.comp hs, hc.comp_left B.map_zero,
      (tsupport_comp_subset B.map_zero _).trans ho⟩
  · have deriv (n : ℕ) : fderiv ℝ (B ∘ v n) = T ∘ fderiv ℝ (v n) := by
      funext x
      exact (B.hasFDerivAt.comp x (((hv n).1.differentiable (by simp)) x).hasFDerivAt).fderiv
    simp_rw [deriv]
    exact liftLimit T hvG
  · filter_upwards [heq] with x hx
    change (∑ i : Fin d, A (B (G x (Pi.single i 1))) i) = f x
    simp only [right]
    exact hx
  · rw [mul_assoc]
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (c := ‖B‖) (g := G) (ae_of_all _ fun x => B.opNorm_comp_le (G x)) p) ?_
    exact mul_le_mul' (le_self_add) hb
