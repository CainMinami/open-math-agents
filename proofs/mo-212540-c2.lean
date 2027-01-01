import OMAStatements.S_mo_212540_c2

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma eventual_bound {A : Set Ω} (E : ℕ → Set Ω) {c : ℝ≥0∞}
    (h : ∀ n, P (E n) ≤ c)
    (ha : ∀ᵐ ω ∂P, ω ∈ A → ∀ᶠ n in atTop, ω ∈ E n) : P A ≤ c := by
  let F := fun n : ℕ => {ω | ∀ m ≥ n, ω ∈ E m}
  have hm : Monotone F := fun _ _ hij _ hi m hm => hi m (hij.trans hm)
  have sub : A ≤ᵐ[P] ⋃ n, F n := by
    filter_upwards [ha] with ω hω hA
    exact mem_iUnion.mpr (eventually_atTop.1 (hω hA))
  refine (measure_mono_ae sub).trans ?_
  rw [hm.measure_iUnion]
  exact iSup_le fun n => (measure_mono (show F n ⊆ E n from
    fun _ hw => hw n le_rfl)).trans (h n)

private lemma sign_bound (h : IsPreBrownianReal B P) (t : ℝ≥0) :
    P {ω | 0 < B t ω} ≤ 1 / 2 := by
  have he : P {ω | 0 < (-B) t ω} = P {ω | 0 < B t ω} := by
    rw [(h.neg.hasLaw_eval t).measure_eq (p := fun x => 0 < x) measurableSet_Ioi,
        (h.hasLaw_eval t).measure_eq (p := fun x => 0 < x) measurableSet_Ioi]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).2
  rw [mul_two]
  nth_rw 1 [← he]
  have hd : Disjoint {ω | 0 < (-B) t ω} {ω | 0 < B t ω} := by
    exact disjoint_left.mpr fun ω hn hp => (neg_pos.mp (show 0 < -B t ω from hn)).not_gt hp
  rw [← measure_union₀ (show NullMeasurableSet {ω | 0 < B t ω} P from (h.aemeasurable t).nullMeasurable measurableSet_Ioi) hd.aedisjoint]
  exact prob_le_one

private lemma brownian_negative_near_zero (h : IsBrownianReal B P)
    (u : ℕ → ℝ≥0) (hu : ∀ n, 0 < u n) (ht : Tendsto u atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ B t ω < 0 := by
  let A := {ω | ∀ᶠ n in atTop, 0 < B (u n) ω}
  have step (s t : ℝ≥0) (hs : 0 < s) :
      P ({ω | 0 < B (s + t) ω - B s ω} ∩ A) ≤ P A / 2 := by
    let v := fun n => (⟨min (u n) s, mem_Iic.mpr (min_le_right (u n) s)⟩ : Iic s)
    let D : Set (Iic s → ℝ) := ⋃ N : ℕ, ⋂ n ≥ N, {f | 0 < f (v n)}
    have md : MeasurableSet D := by
      exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
        MeasurableSet.iInter fun _ => (measurable_pi_apply (v n)) measurableSet_Ioi
    have eq : A = (fun ω (r : Iic s) => B r ω) ⁻¹' D := by
      ext ω
      simp only [A, D, mem_preimage, mem_iUnion, mem_iInter, mem_ofPred_eq]
      rw [← eventually_atTop]
      apply eventually_congr
      filter_upwards [ht.eventually (gt_mem_nhds hs)] with n hn
      simp [v, min_eq_left hn.le]
    have hi := (h.indepFun_shift s).measure_inter_preimage_eq_mul
      {f | 0 < f t} D ((measurable_pi_apply t) measurableSet_Ioi) md
    rw [eq]
    refine hi.le.trans ?_
    refine (mul_le_mul_of_nonneg_right (sign_bound (h.toIsPreBrownianReal.shift s) t) (by positivity)).trans ?_
    rw [← ENNReal.mul_div_right_comm, one_mul]
  have fixed (t : ℝ≥0) : P ({ω | 0 < B t ω} ∩ A) ≤ P A / 2 := by
    refine eventual_bound (fun n => {ω | 0 < B (u n + t) ω - B (u n) ω} ∩ A)
      (fun n => step _ t (hu n)) ?_
    filter_upwards [h.cont, h.eval_zero_ae_eq_zero] with ω hc hz hw
    have lim := (hc.continuousAt.tendsto.comp (ht.add (tendsto_const_nhds (x := t)))).sub
      (hc.continuousAt.tendsto.comp ht)
    simp only [zero_add, hz, sub_zero, Function.comp_def] at lim
    filter_upwards [lim.eventually (lt_mem_nhds hw.1)] with n hn
    exact ⟨hn, hw.2⟩
  have null : P A = 0 := by
    by_contra hn
    apply (ENNReal.half_lt_self hn (measure_ne_top P A)).not_ge
    refine eventual_bound _ (fun n => fixed (u n)) ?_
    exact Eventually.of_forall fun ω hw => (show ∀ᶠ n in atTop, 0 < B (u n) ω from hw).mono
      fun _ hp => ⟨hp, hw⟩
  have nz : ∀ᵐ ω ∂P, ∀ n, B (u n) ω ≠ 0 := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [(h.hasLaw_eval (u n)).measure_eq (p := fun x => x = 0) (measurableSet_singleton 0)]
    exact gaussianReal_absolutelyContinuous 0 (hu n).ne' (measure_singleton 0)
  filter_upwards [nz, show ∀ᵐ ω ∂P, ω ∉ A by simpa [ae_iff] using null] with ω hn ha ε he
  by_contra! hf
  apply ha
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n huε
  exact lt_of_le_of_ne (hf _ (hu n) huε) (hn n).symm

theorem OMA.solution : type_of% @OMA.S_mo_212540_c2.main := by
  intro Ω _ P _ B h p hp S hits τ
  obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  have stop : ∀ᵐ ω ∂P, (hits ω).Nonempty ∧ τ ω = 0 := by
    filter_upwards [h.cont, brownian_negative_near_zero h u hu ht, brownian_negative_near_zero h.neg u hu ht]
      with ω hc hn hp'
    have near (ε : ℝ≥0) (he : 0 < ε) : ∃ t ∈ hits ω, t < ε := by
      obtain ⟨b, hb, hbe, hneg⟩ := hn ε he
      obtain ⟨a, ha, hab, hpos⟩ := hp' b hb
      have pos : 0 < B a ω := neg_neg_iff_pos.mp hpos
      obtain ⟨t, ⟨hat, htb⟩, hz⟩ :=
        intermediate_value_Icc' hab.le hc.continuousOn
          (show (0 : ℝ) ∈ Icc (B b ω) (B a ω) from ⟨hneg.le, pos.le⟩)
      refine ⟨t, ⟨ha.trans_le hat, ?_⟩, htb.trans_lt hbe⟩
      change p / (p - 1) * |B t ω| < S t ω
      change B t ω = 0 at hz
      rw [hz, abs_zero, mul_zero]
      exact pos.trans_le (le_csSup (isCompact_Icc.image hc).bddAbove
        ⟨a, ⟨ha.le, hat⟩, rfl⟩)
    obtain ⟨t, ht', _⟩ := near 1 one_pos
    refine ⟨⟨t, ht'⟩, le_antisymm ?_ (zero_le)⟩
    by_contra! htau
    obtain ⟨s, hs, hlt⟩ := near _ htau
    exact hlt.not_ge (csInf_le ⟨0, fun _ _ => zero_le⟩ hs)
  refine ⟨stop, (integrable_zero Ω ℝ P).congr ?_⟩
  filter_upwards [stop, h.eval_zero_ae_eq_zero] with ω hs hz
  simp [hs.2, hz, Real.zero_rpow (show p ≠ 0 by linarith)]
