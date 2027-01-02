import OMAStatements.S_mo_138520

section
open MeasureTheory Set Filter ExitSupermartingale SpatialExit
open scoped ENNReal Topology

theorem before_observation (z : Bool) {s : ℝ} (hs : s<1) : trajectory z s = 0 := by
  cases z <;> simp [trajectory, hs, show s<2 by linarith]

theorem first_exit_exists (z : Bool) (s a b : ℝ) : (exitSet z s a b).Nonempty := by
  obtain ⟨u, h⟩ := exists_gt (max s (max 2 (3-a)))
  simp only [max_lt_iff] at h
  refine ⟨u, h.1.le, .inl ?_⟩
  cases z <;> simp [trajectory, show ¬u<1 by linarith, show ¬u<2 by linarith,
    max_eq_right (show 0≤u-2 by linarith)] <;> linarith

theorem trajectory_cadlag (z : Bool) (t : ℝ) :
    ContinuousWithinAt (trajectory z) (Ici t) t ∧
      ∃ l : ℝ, Tendsto (trajectory z) (𝓝[<] t) (𝓝 l) := by
  obtain ⟨j, f, hf, e⟩ : ∃ j f, Continuous f ∧ trajectory z = fun s : ℝ => if s<j then 0 else f s := by
    cases z
    exacts [⟨2, (1 - ·), by fun_prop, rfl⟩, ⟨1, fun s => 1-max 0 (s-2), by fun_prop, rfl⟩]
  rw [e]
  constructor
  · rcases lt_or_ge t j with h | h
    · exact continuousWithinAt_const.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ico_mem_nhdsGE h) fun s hs => if_pos hs.2) (if_pos h)
    · exact hf.continuousWithinAt.congr (fun s hs => if_neg (h.trans hs).not_gt) (if_neg h.not_gt)
  · rcases le_or_gt t j with h | h
    · exact ⟨0, tendsto_const_nhds.congr' <|
        eventuallyEq_of_mem self_mem_nhdsWithin fun s hs => (if_pos (hs.trans_le h)).symm⟩
    · exact ⟨f t, hf.continuousWithinAt.tendsto.congr' <|
        eventuallyEq_of_mem (Ioo_mem_nhdsLT h) fun s hs => (if_neg hs.1.not_gt).symm⟩

instance : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

theorem fair_integral (f : Bool → ℝ) : (∫ b, f b ∂fairCoin) = (f false+f true)/2 := by
  rw [integral_fintype .of_finite]
  simp [fairCoin, Measure.real]; ring

theorem natural_condExp (s : ℝ) (f : Bool → ℝ) : fairCoin[f|naturalObservation s] = observe s f := by
  funext z
  by_cases hs : s<1
  · have h : naturalObservation s = ⊥ := bot_unique <| iSup_le fun t => by
      simp [funext fun z => before_observation z (t.2.trans_lt hs)]
    simp [h, condExp_bot, observe, hs, fair_integral]
  · have h : naturalObservation s = ⊤ := top_unique <| le_iSup_of_le ⟨1, le_of_not_gt hs⟩ fun A _ =>
      ⟨_, (A.toFinite.image (trajectory · 1)).measurableSet, preimage_image_eq A <|
        Bool.injective_iff.2 <| by norm_num [trajectory]⟩
    rw [h, condExp_of_stronglyMeasurable le_rfl .of_discrete .of_finite]
    simp [observe, hs]

theorem shift_start_preserves_exit (x : ℝ → ℝ) (a b s u : ℝ) (h : IsExit x a b s u)
    (hI : x s ∈ Ioo a b) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 s)) (ha : ∀ k, s ≤ r k) :
    ∀ᶠ k in atTop, IsExit x a b (r k) u ∧ x (r k) ∈ Ioo a b := by
  have c : s < u := h.1.lt_of_ne fun e => h.2.1 (e ▸ hI)
  exact (hr.eventually_lt_const c).mono fun k hk =>
    ⟨⟨hk.le, h.2.1, fun t ht => h.2.2 t ⟨(ha k).trans ht.1, ht.2⟩⟩, h.2.2 _ ⟨ha k, hk⟩⟩

theorem continuous_exit_value (x : ℝ → ℝ) (hx : Continuous x) (a b s u : ℝ)
    (h : IsExit x a b s u) (hI : x s ∈ Ioo a b) :
    x u ∈ Icc a b ∧ (x u = a ∨ x u = b) := by
  have c : s < u := h.1.lt_of_ne fun e => h.2.1 (e ▸ hI)
  have d : x u ∈ Icc a b := (isClosed_Icc.preimage hx).closure_subset_iff.2
    (fun t ht => Ioo_subset_Icc_self (h.2.2 t ht)) (by rw [closure_Ico c.ne]; exact right_mem_Icc.2 c.le)
  exact ⟨d, d.1.eq_or_lt.imp Eq.symm fun e => d.2.eq_or_lt.resolve_right fun f => h.2.1 ⟨e, f⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_138520.main :=
  by
  refine ⟨trajectory_cadlag, ?_, ?_, ?_, shift_start_preserves_exit, continuous_exit_value,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z s a b
    have N := first_exit_exists z s a b
    have G := isGLB_csInf N ⟨s, fun _ h => h.1⟩
    exact ⟨⟨G.2 fun _ h => h.1, (isClosed_Iic.union isClosed_Ici).closure_subset <|
      ((trajectory_cadlag z _).1.mono G.1).mem_closure (G.mem_closure N) fun _ h => h.2⟩, G.1⟩
  · intro s a b
    rw [natural_condExp]
    refine ae_of_all _ fun z => ?_
    simp only [observe]
    split_ifs with hs
    · rw [before_observation z hs]
      by_cases h : a<0 ∧ 0<b
      · have c : 2 ≤ firstExit false s a b := le_csInf (first_exit_exists ..) fun t ht => by
          by_contra! c
          rcases ht.2 with d | d <;> simp [trajectory, c] at d <;> linarith
        have e : trajectory false (firstExit false s a b) = 1 - firstExit false s a b := if_neg c.not_gt
        have : trajectory true (firstExit true s a b) ≤ 1 := by
          simp [trajectory]; split_ifs <;> simp
        linarith
      · have c (w : Bool) : firstExit w s a b = s := IsLeast.csInf_eq ⟨⟨le_rfl, by
          rw [before_observation w hs]; by_contra! d; exact h d⟩, fun _ h => h.1⟩
        simp [c, before_observation, hs]
    · have d : s ≤ firstExit z s a b := le_csInf (first_exit_exists ..) fun _ h => h.1
      have := max_le_max_left (0:ℝ) (sub_le_sub_right d 2)
      cases z <;> simp [trajectory] <;> split_ifs <;> linarith
  · intro σ h
    obtain ⟨n, hn⟩ := (eventually_all.2 fun z => (h z).eventually_ge_atTop 1).exists
    refine ⟨n, ?_⟩
    simp only [min_eq_left (hn _), min_eq_left (zero_le_one.trans (hn _))]
    norm_num [fair_integral, trajectory]
  · intro x a b s t u d h hs ht hB hW
    refine (Real.dist_le_of_mem_Icc hB ?_).trans hW
    rcases ht.eq_or_lt with e | e
    · exact e ▸ hB
    · exact Ioo_subset_Icc_self (h.2.2 t ⟨hs, e⟩)
  · intro x s t ε hε hx c hc hS hT
    have h := tendsto_atTop_ciSup hc ⟨t, forall_mem_range.2 fun k => (hT k).2⟩
    have h' := (hx _ (isClosed_Icc.mem_of_tendsto h (.of_forall hT))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h, .of_forall hT⟩)
    have := ((h'.comp (tendsto_add_atTop_nat 1)).sub h').abs
    rw [sub_self, abs_zero] at this
    exact hε.not_ge (ge_of_tendsto' this hS)
  · intro Ω _ μ _ f g hg H
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have m : 0 < μ.real univ + 1 := by positivity
    have d := div_pos hε m
    obtain ⟨h, hh, hc, hm⟩ := H _ d
    have c := (le_abs_self _).trans (norm_integral_le_of_norm_le_const (f := fun ω => g ω - h ω) hc)
    rw [integral_sub hg hh] at c
    have := (mul_le_mul_of_nonneg_left (lt_add_one (μ.real univ)).le d.le).trans_eq (div_mul_cancel₀ ε m.ne')
    linarith
  · intro Ω _ μ Y N hN hY B hB hb hs
    have key k : Integrable (fun ω => Y (min k (N ω)) ω) μ ∧
        ∫ ω, Y (min k (N ω)) ω ∂μ ≤ ∫ ω, Y 0 ω ∂μ := by
      induction k with
      | zero => simp [hY]
      | succ k ih =>
        have hD : MeasurableSet {ω | k < N ω} := measurableSet_lt measurable_const hN
        have i := ((hY (k+1)).sub (hY k)).indicator hD
        have e ω : Y (min (k+1) (N ω)) ω =
            Y (min k (N ω)) ω + {ω | k < N ω}.indicator (Y (k+1) - Y k) ω := by
          by_cases h : k < N ω
          · simp [h, min_eq_left h.le]
          · have h' := le_of_not_gt h
            simp [h, min_eq_right h', min_eq_right (h'.trans k.le_succ)]
        simp only [e]
        refine ⟨ih.1.add i, ?_⟩
        rw [integral_add ih.1 i, integral_indicator hD,
          integral_sub' (hY _).integrableOn (hY _).integrableOn]
        linarith [hs k, ih.2]
    exact le_of_tendsto' (tendsto_integral_of_dominated_convergence B (fun k => (key k).1.1) hB
      (fun k => .of_forall fun ω => hb _ ω)
      (.of_forall fun ω => tendsto_atTop_of_eventually_const (i₀ := N ω) fun k hk => by
        rw [min_eq_right hk])) fun k => (key k).2
  · intro Ω _ μ _ X a b S U r v hP hr hv hM
    have st : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
        IsExit (fun t => X t ω) a b (r k ω) (U ω) ∧ X (r k ω) ω ∈ Ioo a b :=
      hP.mono fun ω h => shift_start_preserves_exit _ a b _ _ h.2.2.1 h.2.1 _ h.2.2.2.1 h.2.2.2.2.1
    have B z y (h : z ∈ Ioo a b → y ∈ Icc a b) : ‖insideValue a b z y‖ ≤ |a|+|b| := by
      unfold insideValue; split_ifs with c
      · exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, (h c).1],
          by linarith [le_abs_self b, abs_nonneg a, (h c).2]⟩
      · rw [norm_zero]; positivity
    refine le_of_tendsto_of_tendsto' (tendsto_integral_of_dominated_convergence _ hv
        (integrable_const (|a|+|b|)) (fun k => hP.mono fun ω h => B _ _ fun c =>
          (continuous_exit_value _ h.1 a b _ _ (h.2.2.2.2.2 k) c).1) ?_)
      (tendsto_integral_of_dominated_convergence _ hr (integrable_const (|a|+|b|))
        (fun k => .of_forall fun ω => B _ _ fun c => Ioo_subset_Icc_self c) ?_) hM
    · filter_upwards [hP, st] with ω h s
      refine tendsto_nhds_of_eventually_eq (s.mono fun k c => ?_)
      have d := h.2.2.2.2.2 k
      rw [insideValue, if_pos c.2, le_antisymm
        (le_of_not_gt fun e => c.1.2.1 (d.2.2 _ ⟨c.1.1, e⟩))
        (le_of_not_gt fun e => d.2.1 (c.1.2.2 _ ⟨d.1, e⟩))]
    · filter_upwards [hP, st] with ω h s
      refine (h.1.continuousAt.tendsto.comp h.2.2.2.1).congr' (s.mono fun k c => ?_)
      exact (if_pos c.2).symm

end
