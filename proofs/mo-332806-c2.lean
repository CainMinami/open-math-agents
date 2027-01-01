import OMAStatements.S_mo_332806_c2

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal
open OMA.S_mo_332806_c2

/- 对可数拓扑基中的每个开集 U，若离开 U 的概率之和发散，
独立乘积下几乎每条样本都无穷多次离开 U。取一条同时具备这些
性质的收敛样本，其极限的每个基邻域的离开概率之和必定有限。
第一 Borel–Cantelli 引理随即将收敛性传给每个耦合。 -/
private theorem common_limit {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {E : Type} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (Y : ∀ n, Ω n → E) (hY : ∀ n, Measurable (Y n))
    (h : ¬ ∀ᵐ w ∂Measure.infinitePi μ,
      ¬ ∃ a : E, Tendsto (fun n => Y n (w n)) atTop (𝓝 a)) :
    ∃ a : E, ∀ Q : Measure (∀ n, Ω n),
      (∀ n, MeasurePreserving (fun w => w n) Q (μ n)) →
      ∀ᵐ w ∂Q, Tendsto (fun n => Y n (w n)) atTop (𝓝 a) := by
  let P := Measure.infinitePi μ
  let bad (U : Set E) (n : ℕ) := (fun w : ∀ k, Ω k => Y n (w n)) ⁻¹' Uᶜ
  have hi := iIndepFun_infinitePi (P := μ) (𝓧 := fun _ => E) (X := Y) hY
  have hgood : ∀ᵐ w ∂P, ∀ U ∈ countableBasis E,
      (∑' n, P (bad U n)) = ∞ → ∃ᶠ n in atTop, w ∈ bad U n := by
    apply (ae_ball_iff (countable_countableBasis E)).2
    intro U hU
    have hm := ((isBasis_countableBasis E).isOpen hU).measurableSet.compl
    by_cases hd : (∑' n, P (bad U n)) = ∞
    · have hs : ∀ n, MeasurableSet (bad U n) :=
        fun n => ((hY n).comp (measurable_pi_apply n)) hm
      have hind : iIndepSet (bad U) P := by
        apply (iIndepSet_iff_meas_biInter hs).2
        intro s
        exact hi.measure_inter_preimage_eq_mul s (sets := fun _ => Uᶜ) (fun _ _ => hm)
      have hmem : limsup (bad U) atTop ∈ ae P :=
        (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hs)).2
          (measure_limsup_eq_one hs hind hd)
      filter_upwards [hmem] with w hw
      exact fun _ => mem_limsup_iff_frequently_mem.1 hw
    · exact ae_of_all _ fun _ he => (hd he).elim
  have hfreq : ∃ᶠ w in ae P, ∃ a : E, Tendsto (fun n => Y n (w n)) atTop (𝓝 a) := h
  obtain ⟨w, ⟨a, ha⟩, hw⟩ := (hfreq.and_eventually hgood).exists
  refine ⟨a, ?_⟩
  intro Q hQ
  have hall : ∀ᵐ v ∂Q, ∀ U ∈ countableBasis E, a ∈ U →
      ∀ᶠ n in atTop, Y n (v n) ∈ U := by
    apply (ae_ball_iff (countable_countableBasis E)).2
    intro U hU
    by_cases hau : a ∈ U
    · have ho := (isBasis_countableBasis E).isOpen hU
      have hsum : (∑' n, P (bad U n)) ≠ ∞ := by
        intro hd
        have hev : ∀ᶠ n in atTop, Y n (w n) ∈ U := ha (ho.mem_nhds hau)
        exact hw U hU hd (hev.mono fun _ hu hbad => hbad hu)
      have heq : ∀ n, Q (bad U n) = P (bad U n) := by
        intro n
        have hp : MeasurePreserving (fun w => w n) P (μ n) :=
          ⟨measurable_pi_apply n, Measure.infinitePi_map_eval μ n⟩
        have hm : NullMeasurableSet (Y n ⁻¹' Uᶜ) (μ n) :=
          (hY n ho.measurableSet.compl).nullMeasurableSet
        exact ((hQ n).measure_preimage hm).trans (hp.measure_preimage hm).symm
      have hfin : (∑' n, Q (bad U n)) ≠ ∞ := by simpa only [heq] using hsum
      filter_upwards [ae_eventually_notMem hfin] with v hv
      exact fun _ => hv.mono fun _ hn => not_not.mp hn
    · exact ae_of_all _ fun _ ha' => (hau ha').elim
  filter_upwards [hall] with v hv
  intro S hS
  obtain ⟨U, hU, hau, hus⟩ := (isBasis_countableBasis E).mem_nhds_iff.mp hS
  exact (hv U hU hau).mono fun _ hn => hus hn

/- 对每个固定时刻的确定性先在有理点同时成立。比较两条右连续
样本路径时，第二条可以随 t 选择，因此不必预设 z 的正则性。 -/
private theorem path_eq {W : Type} [MeasurableSpace W] {Q : Measure W}
    [IsProbabilityMeasure Q] (Z : W → ℝ → ℝ) (z : ℝ → ℝ)
    (hr : ∀ᵐ w ∂Q, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t)
    (he : ∀ t : ℝ, 0 ≤ t → ∀ᵐ w ∂Q, Z w t = z t) :
    ∀ᵐ w ∂Q, ∀ t : ℝ, 0 ≤ t → Z w t = z t := by
  have hrat : ∀ᵐ w ∂Q, ∀ q : ℚ, 0 ≤ (q : ℝ) → Z w q = z q := by
    apply ae_all_iff.2
    intro q
    by_cases h : 0 ≤ (q : ℝ)
    · exact (he q h).mono fun _ hq _ => hq
    · exact ae_of_all _ fun _ hq => (h hq).elim
  filter_upwards [hr, hrat] with w hw hqw
  intro t ht
  obtain ⟨v, ⟨hv, hqv⟩, hvt⟩ := ((hr.and hrat).and (he t ht)).exists
  obtain ⟨u, _, hu, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto t
  have hright : Tendsto (fun n => (u n : ℝ)) atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hu n).le⟩
  have heq : (fun n => Z w (u n)) =ᶠ[atTop] (fun n => Z v (u n)) :=
    Eventually.of_forall fun n =>
      (hqw (u n) (ht.trans (hu n).le)).trans (hqv (u n) (ht.trans (hu n).le)).symm
  exact (tendsto_nhds_unique (((hw t ht).tendsto.comp hright).congr' heq)
    ((hv t ht).tendsto.comp hright)).trans hvt

theorem OMA.solution : type_of% @OMA.S_mo_332806_c2.main := by
  intro Ω m μ hμ ε _ _ b X ito G N hX R hsol
  have eqn (Q : Measure (∀ n, Ω n))
      (hQ : ∀ n, MeasurePreserving (fun w => w n) Q (μ n)) :
      ∀ᵐ w ∂Q, ∀ n, ∀ t : ℝ, 0 ≤ t → X n (w n) t = R n (w n) t :=
    ae_all_iff.2 fun n => (hQ n).quasiMeasurePreserving.ae (hsol n)
  apply or_iff_not_imp_left.mpr
  intro hfail
  have hdet : ∀ t : ℝ, ∃ a : ℝ, 0 ≤ t → ∀ Q : Measure (∀ n, Ω n),
      (∀ n, MeasurePreserving (fun w => w n) Q (μ n)) →
      ∀ᵐ w ∂Q, Tendsto (fun n => X n (w n) t) atTop (𝓝 a) := by
    intro t
    by_cases ht : 0 ≤ t
    · have hnot : ¬ ∀ᵐ w ∂Measure.infinitePi μ,
          ¬ ∃ a : ℝ, Tendsto (fun n => X n (w n) t) atTop (𝓝 a) := by
        intro hdiv
        apply hfail
        refine ⟨t, ht, ?_⟩
        have hp := eqn (Measure.infinitePi μ)
          (fun n => ⟨measurable_pi_apply n, Measure.infinitePi_map_eval μ n⟩)
        filter_upwards [hdiv, hp] with w hw he
        refine ⟨hw, ?_⟩
        rintro ⟨a, ha⟩
        exact hw ⟨a, ha.congr' (Eventually.of_forall fun n => (he n t ht).symm)⟩
      obtain ⟨a, ha⟩ := common_limit μ (fun n w => X n w t) (fun n => hX n t) hnot
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose z hz using hdet
  refine ⟨z, ?_⟩
  intro Q hprob hQ
  constructor
  · intro t ht
    filter_upwards [hz t ht Q hQ, eqn Q hQ] with w hw he
    exact ⟨hw, hw.congr' (Eventually.of_forall fun n => he n t ht)⟩
  · intro Z hr hlim
    apply path_eq Z z hr
    intro t ht
    filter_upwards [hlim t ht, hz t ht Q hQ] with w hw hw'
    exact tendsto_nhds_unique hw hw'
