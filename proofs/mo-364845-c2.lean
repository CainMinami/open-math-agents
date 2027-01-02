import OMAStatements.S_mo_364845_c2

open MeasureTheory ProbabilityTheory Filter Set Topology OMA.S_mo_364845_c2
open scoped ENNReal

namespace Empirical
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]

/- 对任意起点，中心极限定理给出同一个越界概率下界。 -/
private lemma crossing (X : ℕ → Ω → ℝ) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h0 : ∀ i, (∫ ω, X i ω ∂P) = 0) (h2 : MemLp (X 0) 2 P)
    (k : ℕ) :
    gaussianReal 0 Var[X 0; P].toNNReal (Ioi 4) ≤
      P {ω | ∃ n : ℕ, k ≤ n ∧ 0 < n ∧
        4 * Real.sqrt n < ∑ i ∈ Finset.range n, X (k+i) ω} := by
  let Y := fun i => X (k+i)
  have d (i) : IdentDistrib (Y i) (Y 0) P P :=
    (hd _).trans (hd _).symm
  have hy : iIndepFun Y P := hi.precomp (add_right_injective k)
  have ht := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := gaussianReal 0 Var[Y 0; P].toNNReal))
    ((hd k).memLp_iff.mpr h2 : MemLp (Y 0) 2 P) hy d
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht.tendsto
    (isOpen_Ioi (a := (4 : ℝ)))
  have he : Var[Y 0; P] = Var[X 0; P] := (hd k).variance_eq
  rw [← he]
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hl
  refine hl.trans (liminf_le_of_le (by isBoundedDefault) ?_)
  · intro b hb
    obtain ⟨n, hn, hnk, hnp⟩ := (hb.and ((eventually_ge_atTop k).and
      (eventually_gt_atTop 0))).exists
    refine hn.trans ?_
    rw [Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n) measurableSet_Ioi]
    apply measure_mono
    intro ω hω
    refine ⟨n, hnk, hnp, ?_⟩
    change 4 < (Real.sqrt n)⁻¹ * ((∑ i ∈ Finset.range n, Y i ω) - n * (∫ ω, Y 0 ω ∂P)) at hω
    rw [show (∫ ω, Y 0 ω ∂P) = 0 from h0 _, mul_zero, sub_zero, inv_mul_eq_div] at hω
    exact (lt_div_iff₀ (by positivity : 0 < Real.sqrt n)).mp hω

private lemma often (A : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (A i))
    {c : ℝ≥0∞} (hc : ∀ i, c ≤ P (A i)) :
    c ≤ P (⋂ k, ⋃ i ≥ k, A i) := by
  have ha : Antitone (fun k => ⋃ i ≥ k, A i) := by
    intro k l h
    exact iUnion₂_mono' fun i hi => ⟨i, h.trans hi, Subset.rfl⟩
  rw [ha.measure_iInter (fun k => (MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => hm i).nullMeasurableSet) ⟨0, measure_ne_top P _⟩]
  exact le_iInf fun i => (hc i).trans (measure_mono (fun _ h => mem_iUnion₂.mpr ⟨i, le_rfl, h⟩))

private def hit (X : ℕ → Ω → ℝ) (k : ℕ) : Set Ω :=
  {ω | ∃ n : ℕ, k ≤ n ∧ 0 < n ∧
    4 * Real.sqrt n < ∑ i ∈ Finset.range n, X (k+i) ω}

private lemma measurableHit (X : ℕ → Ω → ℝ) (k : ℕ)
    (hm : ∀ j ≥ k, Measurable (X j)) : MeasurableSet (hit X k) := by
  unfold hit
  simp only [ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun n => .inter (by simp) (.inter (by simp) ?_)
  exact measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun i _ => hm _ (Nat.le_add_right _ _))

/- 任意晚的起点都能出现越界是尾事件，由零一律其概率为一。 -/
private lemma full (X : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X P) (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h0 : ∀ i, (∫ ω, X i ω ∂P) = 0) (h2 : MemLp (X 0) 2 P)
    (hv : Var[X 0; P] ≠ 0) :
    P (⋂ k, ⋃ i ≥ k, hit X i) = 1 := by
  let m := fun j => MeasurableSpace.comap (X j) inferInstance
  have mt : MeasurableSet[limsup m atTop] (⋂ k, ⋃ i ≥ k, hit X i) := by
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro b
    have he : (⋂ k, ⋃ i ≥ k, hit X i) = ⋂ k, ⋃ i ≥ max k b, hit X i := by
      ext ω
      simp only [mem_iInter, mem_iUnion]
      exact ⟨fun h k => h _, fun h k => by
        obtain ⟨i, hi', hi''⟩ := h k
        exact ⟨i, (le_max_left _ _).trans hi', hi''⟩⟩
    rw [he]
    refine .iInter fun k => .iUnion fun i => .iUnion fun hi' => ?_
    let _ : MeasurableSpace Ω := ⨆ l ≥ b, m l
    apply measurableHit
    intro j hj
    exact measurable_iff_comap_le.mpr
      (le_iSup₂ (f := fun l (_ : b ≤ l) => m l) j
        ((le_max_right k b).trans (hi'.trans hj)))
  have hz := measure_zero_or_one_of_measurableSet_limsup_atTop
    (s := m) (μ := P) (fun j => (hm j).comap_le) hi mt
  refine hz.resolve_left fun hz' => ?_
  have hl := often (P := P) (hit X) (fun k => measurableHit X k (fun j _ => hm j))
    (crossing X hi hd h0 h2)
  rw [hz', nonpos_iff_eq_zero] at hl
  have hv' : Var[X 0; P].toNNReal ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (lt_of_le_of_ne (variance_nonneg _ _) hv.symm))
  have hvol := gaussianReal_absolutelyContinuous' 0 hv' hl
  simp at hvol


private def window (X : ℕ → Ω → ℝ) (k N : ℕ) : Set Ω :=
  {ω | ∃ m : ℕ, k ≤ m ∧ m ≤ N ∧ Real.sqrt m < |∑ i ∈ Finset.range m, X i ω|}

private lemma measurableWindow (X : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (k N : ℕ) : MeasurableSet (window X k N) := by
  unfold window
  simp only [ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun n => .inter (by simp) (.inter (by simp) ?_)
  exact measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun i _ => hm i).abs

omit [IsProbabilityMeasure P] in
private lemma finiteWindow (X : ℕ → Ω → ℝ) (k : ℕ)
    (h : P (⋂ a, ⋃ i ≥ a, hit X i) = 1) :
    ∃ N, k ≤ N ∧ (1 / 2 : ℝ≥0∞) < P (window X k N) := by
  have hm : Monotone (window X k) := by
    rintro a b hab ω ⟨m, h1, h2, h3⟩
    exact ⟨m, h1, h2.trans hab, h3⟩
  have hs : (⋂ a, ⋃ i ≥ a, hit X i) ⊆ ⋃ N, window X k N := by
    intro ω hω
    obtain ⟨a, ha, hn⟩ := mem_iUnion₂.mp (mem_iInter.mp hω k)
    obtain ⟨n, han, hp, hbig⟩ := hn
    apply mem_iUnion.mpr
    by_cases hsmall : Real.sqrt a < |∑ i ∈ Finset.range a, X i ω|
    · exact ⟨a, a, ha, le_rfl, hsmall⟩
    refine ⟨a+n, a+n, by omega, le_rfl, ?_⟩
    rw [Finset.sum_range_add]
    have hle : Real.sqrt a ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast han)
    have hle' : Real.sqrt (↑(a+n) : ℝ) ≤ 2 * Real.sqrt n := by
      rw [Nat.cast_add]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
        Real.sq_sqrt (by positivity : (0:ℝ) ≤ a + (n : ℝ)), Real.sqrt_nonneg (n : ℝ),
        show (a : ℝ) ≤ n by exact_mod_cast han]
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith [neg_le_abs (∑ i ∈ Finset.range a, X i ω), Real.sqrt_nonneg (n : ℝ)]
  have hl := measure_mono (μ := P) hs
  rw [h, hm.measure_iUnion] at hl
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp (lt_of_lt_of_le (by norm_num : (1/2 : ℝ≥0∞) < 1) hl)
  exact ⟨max k N, le_max_left _ _, hN.trans_le (measure_mono (hm (le_max_right _ _)))⟩

/- 取首个覆盖 n 的右端点的下标，保证每个测试函数在相应区间内都可选。 -/
private lemma delay (N : ℕ → ℕ) (hn : ∀ k, k ≤ N k) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ k n : ℕ, n ≤ N k → 1 / ((k : ℝ)+1) ≤ δ n := by
  classical
  have hex (n : ℕ) : ∃ k, n ≤ N k := ⟨n, hn n⟩
  let f := fun n => Nat.find (hex n)
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_gt_atTop ((Finset.range k).sup N)] with n hn'
    by_contra! h
    have hle : N (f n) ≤ (Finset.range k).sup N :=
      Finset.le_sup (f := N) (Finset.mem_range.mpr h)
    exact hn'.not_ge ((Nat.find_spec (hex n)).trans hle)
  refine ⟨fun n => 1 / ((f n : ℝ)+1), fun n => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hf, ?_⟩
  intro k n h
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (Nat.find_min' (hex n) h)) _)


omit [MeasurableSpace S] in
private lemma pointBound {g : S → ℝ} (hb : BddAbove (range fun x => |g x|)) (x : S) :
    |g x| ≤ uniformNorm g := le_csSup hb ⟨x, rfl⟩

private lemma largeWindow {Z : ℕ → Ω → S} (hz : ∀ i, MeasurePreserving (Z i) P Q)
    (hi : iIndepFun Z P) {g : S → ℝ} (hg : Measurable g)
    (hb : BddAbove (range fun x => |g x|)) (h0 : (∫ x, g x ∂Q) = 0)
    (hne : ¬ ∀ᵐ x ∂Q, g x = 0) (k : ℕ) :
    ∃ N, k ≤ N ∧ (1/2 : ℝ≥0∞) < P (window (fun i => g ∘ Z i) k N) := by
  let X := fun i => g ∘ Z i
  have hd (i) : IdentDistrib (X i) g P Q := by
    refine ⟨(hg.comp (hz i).measurable).aemeasurable, hg.aemeasurable, ?_⟩
    rw [show X i = g ∘ Z i from rfl, ← Measure.map_map hg (hz i).measurable, (hz i).map_eq]
  have hm : MemLp g 2 Q := MemLp.of_bound hg.aestronglyMeasurable (uniformNorm g)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact pointBound hb x)
  refine finiteWindow X k (full X (fun i => hg.comp (hz i).measurable)
    (hi.comp (fun _ => g) (fun _ => hg)) (fun i => (hd i).trans (hd 0).symm)
    (fun i => (hd i).integral_eq.trans h0) ((hd 0).memLp_iff.mpr hm) ?_)
  rw [(hd 0).variance_eq]
  intro h
  exact hne (by simpa only [h0] using ae_eq_integral_of_variance_eq_zero hm h)

end Empirical

open Empirical

theorem OMA.solution : type_of% @OMA.S_mo_364845_c2.main := by
  intro Ω S mΩ mS P pP Q pQ Z hz hi G hzero hg hsep
  have : Nonempty S := nonempty_of_isProbabilityMeasure Q
  constructor
  · intro h
    by_contra! hn
    have hex (k : ℕ) : ∃ g ∈ G, uniformNorm g ≤ 1 / ((k:ℝ)+1) ∧ ¬ ∀ᵐ x ∂Q, g x = 0 := by
      simpa using hn (1 / ((k:ℝ)+1)) (by positivity)
    choose g hgG hnorm hne using hex
    have hw (k : ℕ) := largeWindow hz hi (hg _ (hgG k)).1 (hg _ (hgG k)).2.1
      (hg _ (hgG k)).2.2.2 (hne k) k
    choose N hnN hN using hw
    obtain ⟨δ, hp, ht, hd⟩ := delay N hnN
    let A := fun k => window (fun i => g k ∘ Z i) k (N k)
    have hl := often (P := P) A (fun k => measurableWindow _
      (fun i => (hg _ (hgG k)).1.comp (hz i).measurable) _ _) (fun k => (hN k).le)
    have he : P (⋂ k, ⋃ i ≥ k, A i) = 0 := by
      apply measure_mono_null _ (ae_iff.mp (h δ hp ht))
      intro ω hω hc
      obtain ⟨b, hb⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds zero_lt_one))
      obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.mp (mem_iInter.mp hω (b+1))
      obtain ⟨n, hkn, hnN', hlarge⟩ := hwk
      have hpos : 0 < n := by omega
      have hlt := hb n (by omega)
      apply hlt.not_ge
      refine le_trans ?_ (le_csSup ?_ ⟨g k, ⟨hgG k, (hnorm k).trans (hd k n hnN')⟩, rfl⟩)
      · dsimp only
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), le_div_iff₀ (by positivity), one_mul]
        exact hlarge.le
      · refine ⟨((n:ℝ) * δ n) / Real.sqrt n, ?_⟩
        rintro _ ⟨f, ⟨hf, hf'⟩, rfl⟩
        dsimp only
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simpa using (Finset.sum_le_sum (s := Finset.range n)
          (fun i _ => (pointBound (hg f hf).2.1 (Z i ω)).trans hf'))
    rw [he] at hl
    norm_num at hl
  · rintro ⟨r, hr, hlocal⟩ δ hp ht
    obtain ⟨D, hD, hd⟩ := hsep
    have hcommon : ∀ᵐ ω ∂P, ∀ i j, uniformNorm (D j) ≤ r → D j (Z i ω) = 0 := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
      by_cases hj : uniformNorm (D j) ≤ r
      · filter_upwards [(hz i).quasiMeasurePreserving.ae (hlocal _ (hD j) hj)] with ω hω
        exact fun _ => hω
      · exact ae_of_all _ fun _ h => (hj h).elim
    filter_upwards [hcommon] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (gt_mem_nhds (half_pos hr))] with n hn
    have hz' (f) (hf : f ∈ G) (hf' : uniformNorm f ≤ δ n) (i : ℕ) :
        f (Z i ω) = 0 := by
      by_contra hne
      let ε := min (r/2) (|f (Z i ω)| / 2)
      obtain ⟨j, hj⟩ := hd f hf ε (lt_min (half_pos hr) (half_pos (abs_pos.mpr hne)))
      have hjr : uniformNorm (D j) ≤ r := by
        refine csSup_le (range_nonempty _) ?_
        rintro _ ⟨x, rfl⟩
        have h1 := (pointBound (hg f hf).2.1 x).trans hf'
        have h2 := (hj x).trans (min_le_left _ _)
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith
      have he := (hj (Z i ω)).trans (min_le_right _ _)
      rw [hω i j hjr, sub_zero] at he
      linarith [abs_pos.mpr hne]
    have hzn : uniformNorm (0 : S → ℝ) ≤ δ n := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      simpa using (hp n).le
    symm
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨_, 0, ⟨hzero, hzn⟩, rfl⟩ ?_ ?_
    · rintro _ ⟨f, ⟨hf, hf'⟩, rfl⟩
      simp [hz' f hf hf']
    · intro b hb
      exact ⟨_, ⟨0, ⟨hzero, hzn⟩, rfl⟩, hb.trans_le (abs_nonneg _)⟩
