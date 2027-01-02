import OMAStatements.S_mo_282557_c2

namespace OMA.S_mo_282557_c2
open Filter
noncomputable section

private def energy (b : State) (T : ℝ) (z : D) : ℝ :=
  ∫ s in (0 : ℝ)..T, b (flow z (s-T)) ^ 2

private lemma energy_pos {b : State} {T : ℝ} (ht : 0 < T) (h : Hits b T) (z : D) :
    0 < energy b T z := by
  obtain ⟨s, hs, hb⟩ := h z
  refine intervalIntegral.integral_pos (f := fun r => b (flow z (r-T)) ^ 2) ht ?_ ?_ ⟨s, hs, sq_pos_of_ne_zero hb⟩
  · apply Continuous.continuousOn
    unfold flow
    fun_prop
  · exact fun _ _ => sq_nonneg _

private lemma energy_cont (b : State) (T : ℝ) : Continuous (energy b T) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z s => b (flow z (s-T)) ^ 2) (a₀ := 0)
    (by unfold Function.uncurry flow; fun_prop) (continuous_const (y := T))

private lemma steer (a : ℝ) {b : State} {T : ℝ} (ht : 0 < T) (h : Hits b T) :
    Exact a b T := by
  intro u v
  let q : State := ⟨fun z => (v z - Real.exp (a*T) * u (flow z (-T))) / energy b T z,
    Continuous.div (by unfold flow; fun_prop) (energy_cont b T)
      (fun z => (energy_pos ht h z).ne')⟩
  let f : Input := ⟨fun p => Real.exp (-(a*(T-p.1))) * b p.2 * q (flow p.2 (T-p.1)),
    by unfold flow; fun_prop⟩
  refine ⟨f, fun z => ?_⟩
  have hi : (∫ s in (0 : ℝ)..T, Real.exp (a*(T-s)) * b (flow z (s-T)) *
      f (s, flow z (s-T))) = energy b T z * q z := by
    unfold energy
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro s _
    have back : flow (flow z (s-T)) (T-s) = z := by
      ext1
      · simp only [flow, AddCircle.coe_sub]; abel
      · rfl
    change _ * (Real.exp (-(a*(T-s))) * b (flow z (s-T)) *
      q (flow (flow z (s-T)) (T-s))) = _
    rw [back, Real.exp_neg]
    field_simp
  unfold sol
  rw [hi]
  change _ + energy b T z * ((_ - _) / energy b T z) = _
  rw [mul_div_cancel₀ _ (energy_pos ht h z).ne']
  ring

private lemma missed (a : ℝ) {b : State} {T : ℝ} (ht : 0 < T) (h : ¬ Hits b T) :
    ¬ Approx a b T ∧ ¬ NullCtrl a b T := by
  unfold Hits at h
  push Not at h
  obtain ⟨z, hz⟩ := h
  have free (u : State) (f : Input) :
      sol a b u f T z = Real.exp (a*T) * u (flow z (-T)) := by
    unfold sol
    have he : (∫ s in (0 : ℝ)..T, Real.exp (a*(T-s)) * b (flow z (s-T)) *
        f (s, flow z (s-T))) = ∫ _s in (0 : ℝ)..T, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht.le] at hs
      simp [hz s hs]
    simp [he]
  constructor
  · intro ha
    obtain ⟨f, hf⟩ := ha 0 (ContinuousMap.const D 1) 1 one_pos
    simpa [free] using hf z
  · intro hn
    obtain ⟨f, hf⟩ := hn (ContinuousMap.const D 1)
    simpa [free, Real.exp_ne_zero] using hf z

private lemma criterion (a : ℝ) (b : State) (T : ℝ) (ht : 0 < T) :
    (Exact a b T ↔ Hits b T) ∧ (Approx a b T ↔ Hits b T) ∧
    (NullCtrl a b T ↔ Hits b T) := by
  have en (he : Exact a b T) : NullCtrl a b T := fun u => he u 0
  have ea (he : Exact a b T) : Approx a b T := by
    intro u v ε hε
    obtain ⟨f, hf⟩ := he u v
    exact ⟨f, fun z => by simpa [hf] using hε⟩
  have nh : NullCtrl a b T → Hits b T := fun hn =>
    Classical.byContradiction fun h => (missed a ht h).2 hn
  exact ⟨⟨nh ∘ en, steer a ht⟩,
    ⟨fun ha => Classical.byContradiction fun h => (missed a ht h).1 ha, ea ∘ steer a ht⟩,
    ⟨nh, en ∘ steer a ht⟩⟩

private lemma estimate (a : ℝ) (b u : State) (t : ℝ) (z : D) :
    |sol a b u 0 t z| ≤ Real.exp (a*t) * ‖u‖ := by
  simp only [sol, ContinuousMap.zero_apply, mul_zero, intervalIntegral.integral_zero,
    add_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (Real.exp_pos _).le

private lemma stability (a : ℝ) (b : State) : Strong a b ↔ a < 0 := by
  constructor
  · intro h
    by_contra! ha
    obtain ⟨R, hR⟩ := h (ContinuousMap.const D 1) 1 one_pos
    have hh := hR (max R 0) (le_max_left _ _) (0, ⟨0, by simp⟩)
    have hm := Real.one_le_exp (show 0 ≤ a * max R 0 from
      mul_nonneg ha (le_max_right _ _))
    exact (not_lt_of_ge hm) (by simpa [sol, abs_of_pos (Real.exp_pos _)] using hh)
  · intro ha u ε hε
    have he : Tendsto (fun t : ℝ => Real.exp (a*t) * ‖u‖) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg ha).2 tendsto_id)).mul_const ‖u‖
    obtain ⟨R, hR⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hε))
    exact ⟨R, fun t ht z => lt_of_le_of_lt (estimate a b u t z) (hR t ht)⟩

private def strip : State := ⟨fun z => max (1/4 - ‖z.1‖) 0, by fun_prop⟩

private lemma outside (z : D) (hz : 1/4 ≤ ‖z.1‖) : strip z = 0 :=
  max_eq_right (sub_nonpos.mpr hz)

private lemma fullTurn (T : ℝ) (ht : 1 ≤ T) : Hits strip T := by
  intro z
  let s := AddCircle.equivIco (1 : ℝ) 0 ((T : X) - z.1)
  refine ⟨s.val, ⟨s.property.1, le_trans (by simpa using s.property.2.le) ht⟩, ?_⟩
  have hs : (s.val : X) = (T : X) - z.1 := AddCircle.coe_equivIco
  have hx : (flow z (s.val-T)).1 = 0 := by
    simp only [flow, AddCircle.coe_sub, hs]
    abel
  change max (1/4 - ‖(flow z (s.val-T)).1‖) 0 ≠ (0 : ℝ)
  rw [hx]
  norm_num

end
end OMA.S_mo_282557_c2

open OMA.S_mo_282557_c2

theorem OMA.solution : type_of% @OMA.S_mo_282557_c2.main := by
  refine ⟨criterion, stability, ?_, ?_⟩
  · let b : State := ⟨fun z => strip z * max (z.2.val - 1/2) 0, by fun_prop⟩
    refine ⟨b, ⟨⟨(0, ⟨1, by simp⟩), by norm_num [b, strip]⟩,
      fun z hz => by simp [b, outside z hz]⟩, ?_, ?_⟩
    · intro u t ht z
      have he := estimate (-1) b u t z
      rw [neg_one_mul] at he
      refine ⟨he, he.trans ?_⟩
      rw [Real.exp_neg, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (by linarith [Real.add_one_le_exp t])
    · intro T ht
      apply missed (-1) ht
      intro h
      obtain ⟨s, _, hs⟩ := h (0, ⟨0, by simp⟩)
      apply hs
      norm_num [b, flow]
  · refine ⟨strip, ⟨⟨(0, ⟨0, by simp⟩), by norm_num [strip]⟩, outside⟩,
      fun h => (lt_irrefl (0 : ℝ)) ((stability 0 strip).mp h), ?_⟩
    exact fun T ht => steer 0 (lt_of_lt_of_le zero_lt_one ht) (fullTurn T ht)
