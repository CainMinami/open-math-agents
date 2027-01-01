import OMAStatements.S_mo_220333_c2
open MeasureTheory Filter Set OMA.S_mo_220333_c2
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X}

private noncomputable def peak (T : X → X) (g : X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => max 0 (g x + peak T g n (T x))

private lemma maximal (h : Ergodic T μ) {g : X → ℝ} (hi : Integrable g μ)
    (hu : ∀ᵐ x ∂μ, ¬ ∃ c : ℝ, ∀ n, birkhoffSum T g n x ≤ c) :
    0 ≤ ∫ x, g x ∂μ := by
  have hp := h.toMeasurePreserving
  have pos (n : ℕ) (x : X) : 0 ≤ peak T g n x := by
    cases n <;> simp [peak]
  have mono (x : X) : Monotone (fun n => peak T g n x) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing x with
    | zero => exact pos 1 x
    | succ n ih =>
      simp only [peak]
      exact max_le_max le_rfl (add_le_add_right (ih (T x)) _)
  have major (n : ℕ) (x : X) : birkhoffSum T g n x ≤ peak T g n x := by
    induction n generalizing x with
    | zero => simp [peak]
    | succ n ih =>
      rw [birkhoffSum_succ', peak]
      exact (add_le_add_right (ih (T x)) _).trans (le_max_right _ _)
  have integ (n : ℕ) : Integrable (peak T g n) μ := by
    induction n with
    | zero => exact integrable_const _
    | succ n ih =>
      exact (integrable_const (0 : ℝ)).sup (hi.add (hp.integrable_comp_of_integrable ih))
  let F := fun (n : ℕ) (x : X) => peak T g (n+1) x - peak T g n (T x)
  have fi (n : ℕ) : Integrable (F n) μ :=
    (integ (n+1)).sub (hp.integrable_comp_of_integrable (integ n))
  have fn (n : ℕ) : 0 ≤ ∫ x, F n x ∂μ := by
    have eq : ∫ x, peak T g n (T x) ∂μ = ∫ x, peak T g n x ∂μ := by
      rw [← integral_map hp.aemeasurable (f := peak T g n)
        (by rw [hp.map_eq]; exact (integ n).aestronglyMeasurable), hp.map_eq]
    unfold F
    have ic : Integrable (fun x => peak T g n (T x)) μ :=
      hp.integrable_comp_of_integrable (integ n)
    rw [integral_sub (integ (n+1)) ic, eq]
    exact sub_nonneg.mpr (integral_mono (integ n) (integ (n+1))
      (fun x => mono x (Nat.le_succ n)))
  have lim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (nhds (∫ x, g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
      (fun n => (fi n).aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      apply ae_of_all
      intro x
      simp only [F, peak, Real.norm_eq_abs]
      rcases le_total 0 (g x + peak T g n (T x)) with ha|ha
      · rw [max_eq_right ha, add_sub_cancel_right]
      · rw [max_eq_left ha, zero_sub, abs_neg, abs_of_nonneg (pos n (T x))]
        linarith [neg_le_abs (g x)]
    · filter_upwards [hu] with x hx
      push Not at hx
      obtain ⟨n,hn⟩ := hx 0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      have hh : 0 < peak T g (m+1) x :=
        (hn.trans_le (major n x)).trans_le (mono x (by omega))
      rw [peak, lt_max_iff] at hh
      simp only [F, peak, max_eq_right (hh.resolve_left (lt_irrefl _)).le,
        add_sub_cancel_right]
  exact ge_of_tendsto' lim fn

private lemma boundedSums (h : Ergodic T μ) {g : X → ℝ}
    (hm : Measurable g) (hi : Integrable g μ) (hn : (∫ x, g x ∂μ) < 0) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, ∀ n, birkhoffSum T g n x ≤ c := by
  let S := {x | ∃ c : ℝ, ∀ n, birkhoffSum T g n x ≤ c}
  have ms : MeasurableSet S := by
    have e : S = ⋃ k : ℕ, ⋂ n : ℕ, {x | birkhoffSum T g n x ≤ (k : ℝ)} := by
      ext x
      simp only [S, mem_ofPred_eq, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨c,hc⟩
        obtain ⟨k,hk⟩ := exists_nat_gt c
        exact ⟨k,fun n => (hc n).trans hk.le⟩
      · rintro ⟨k,hk⟩
        exact ⟨k,hk⟩
    rw [e]
    refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      measurableSet_le ?_ measurable_const
    unfold birkhoffSum
    exact Finset.measurable_fun_sum _ fun i _ => hm.comp (h.measurable.iterate i)
  have inv : T ⁻¹' S = S := by
    ext x
    constructor
    · rintro ⟨c,hc⟩
      refine ⟨max 0 (g x + c), ?_⟩
      rintro (_|n)
      · simp
      · rw [birkhoffSum_succ']
        exact (add_le_add_right (hc n) _).trans (le_max_right _ _)
    · rintro ⟨c,hc⟩
      refine ⟨c - g x, fun n => ?_⟩
      specialize hc (n+1)
      rw [birkhoffSum_succ'] at hc
      linarith
  rcases h.toPreErgodic.ae_mem_or_ae_notMem ms inv with hs|hs
  · exact hs
  exact (hn.not_ge (maximal h hi hs)).elim

private lemma upper (h : Ergodic T μ) {g : X → ℝ}
    (hm : Measurable g) (hi : Integrable g μ) :
    ∀ᵐ x ∂μ, ∀ b : ℝ, (∫ y, g y ∂μ) < b →
      ∀ᶠ n : ℕ in atTop, birkhoffSum T g n x / n < b := by
  have H : ∀ᵐ x ∂μ, ∀ q : ℚ, (∫ y, g y ∂μ) < (q : ℝ) →
      ∃ c : ℝ, ∀ n, birkhoffSum T (g - fun _ => (q : ℝ)) n x ≤ c := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases hq : (∫ y, g y ∂μ) < (q : ℝ)
    · have hn : (∫ x, (g x - (q : ℝ)) ∂μ) < 0 := by
        rw [integral_sub hi (integrable_const _)]
        simpa using sub_neg.mpr hq
      filter_upwards [boundedSums h (hm.sub measurable_const)
        (hi.sub (integrable_const (q : ℝ))) hn] with x hx
      exact fun _ => hx
    · exact ae_of_all _ fun _ h' => (hq h').elim
  filter_upwards [H] with x hx
  intro b hb
  obtain ⟨q,hq,hqb⟩ := exists_rat_btwn hb
  obtain ⟨c,hc⟩ := hx q hq
  have ht : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hqb)),
    eventually_gt_atTop 0] with n hn hn0
  have hp : (0 : ℝ) < n := by exact_mod_cast hn0
  have hh := (div_lt_iff₀ hp).mp hn
  specialize hc n
  rw [birkhoffSum_sub] at hc
  simp [birkhoffSum, Finset.sum_const] at hc
  unfold birkhoffSum
  apply (div_lt_iff₀ hp).mpr
  linarith

private lemma freq (h : Ergodic T μ) {A : Set X} (ha : MeasurableSet A) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => hits T A x n / n) atTop (nhds (μ.real A)) := by
  let g := A.indicator (fun _ => (1 : ℝ))
  have hm : Measurable g := measurable_const.indicator ha
  have hi : Integrable g μ := (integrable_const _).indicator ha
  have he : (∫ x, g x ∂μ) = μ.real A := integral_indicator_one ha
  rw [← he]
  filter_upwards [upper h hm hi, upper h hm.neg hi.neg] with x hx hy
  refine tendsto_order.mpr ⟨?_,hx⟩
  intro a ha'
  have hl : (∫ y, (-g) y ∂μ) < -a := by
    simp only [Pi.neg_apply, integral_neg, neg_lt_neg_iff, ha']
  filter_upwards [hy (-a) hl] with n hn
  rw [birkhoffSum_neg, neg_div, neg_lt_neg_iff] at hn
  exact hn

theorem OMA.solution : type_of% @OMA.S_mo_220333_c2.main := by
  intro X m μ p T A h ha
  have he := freq h (show MeasurableSet (entries T A) from
    (h.measurable ha).diff ha)
  refine ⟨he, fun hA hC => ?_⟩
  have hne : μ (entries T A) ≠ 0 := by
    intro hz
    have hs : T ⁻¹' A ≤ᵐ[μ] A := by
      change ∀ᵐ x ∂μ, x ∈ T ⁻¹' A → x ∈ A
      apply ae_iff.mpr
      simpa only [_root_.not_imp, entries, Set.sdiff_eq, Set.preimage, Set.inter_def,
        Set.mem_compl_iff, Set.mem_ofPred_eq] using hz
    rcases h.ae_empty_or_univ_of_preimage_ae_le' ha.nullMeasurableSet hs
      (measure_ne_top μ A) with hh|hh
    · exact hA ((measure_congr hh).trans measure_empty)
    · exact hC ((measure_congr hh.compl).trans (by simp))
  have hp : 0 < μ.real (entries T A) :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  refine ⟨hp, ?_⟩
  filter_upwards [he, h.toMeasurePreserving.quasiMeasurePreserving.ae (freq h ha)]
    with x hx hy
  have h0 : Tendsto (fun n : ℕ => A.indicator (fun _ => (1 : ℝ)) x / (n : ℝ))
      atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hn := h0.add hy
  have hd := h0.add hx
  rw [zero_add] at hn hd
  apply (hn.div hd hp.ne').congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have nz : (n : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply, visits, hits, birkhoffSum_succ', ← add_div, div_div_div_cancel_right₀ nz]
