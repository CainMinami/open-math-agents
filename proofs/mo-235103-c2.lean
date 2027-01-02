import OMAStatements.S_mo_235103_c2

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Wiener
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} {c : ℝ → ℝ}

-- The increment to a deterministic endpoint is independent of the entire past.
omit [IsProbabilityMeasure P] in
lemma past (h : IsPreBrownianReal W P) (hab : a ≤ b) :
    IndepFun (fun ω (t : Iic a) => W t ω) (W b - W a) P := by
  have hi := (h.indepFun_shift a).symm.comp (measurable_id)
    (measurable_pi_apply (a := b - a) (X := fun _ : ℝ≥0 => ℝ))
  simp only [Function.comp_def, id_eq, add_tsub_cancel_of_le hab] at hi
  exact hi

lemma joint (h : IsPreBrownianReal W P) (hab : a ≤ b) :
    HasLaw (fun ω => (W a ω, W b ω - W a ω))
      ((gaussianReal 0 a).prod (gaussianReal 0 (b - a))) P := by
  have hi : IndepFun (W a) (W b - W a) P :=
    (past h hab).comp (measurable_pi_apply (⟨a, mem_Iic.mpr le_rfl⟩ : Iic a)) measurable_id
  have hl : HasLaw (W b - W a) (gaussianReal 0 (b - a)) P := by
    have hu := (h.shift a).hasLaw_eval (b - a)
    simp only [add_tsub_cancel_of_le hab] at hu
    exact hu
  exact hi.hasLaw_prod (h.hasLaw_eval a) hl

lemma avoid_graph (h : IsPreBrownianReal W P) (hab : a < b) (hc : Measurable c) :
    ∀ᵐ ω ∂P, W b ω - W a ω ≠ c (W a ω) := by
  let _ : NullSingletonClass (gaussianReal 0 (b - a)) :=
    nullSingletonClass_gaussianReal (tsub_pos_of_lt hab).ne'
  have hm : MeasurableSet {z : ℝ × ℝ | z.2 ≠ c z.1} :=
    (measurableSet_eq_fun measurable_snd (hc.comp measurable_fst)).compl
  apply ((joint h hab.le).ae_iff (p := fun z => z.2 ≠ c z.1)
    (measurableSet_setOfPred.mp hm)).mpr
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  exact ae_of_all _ fun x => by simp [ae_iff]

omit [IsProbabilityMeasure P] in
lemma balance {t : ℝ≥0} (h : IsPreBrownianReal W P) (ht : t ≤ b)
    {A : Set (Iic t → ℝ)} (hA : MeasurableSet A) :
    let E := (fun ω (s : Iic t) => W s ω) ⁻¹' A
    P (E ∩ {ω | W b ω < W t ω}) = P (E ∩ {ω | W t ω < W b ω}) := by
  intro E
  have hi := past h ht
  have hl := h.hasLaw_sub b t
  have hr := h.hasLaw_sub t b
  rw [nndist_comm] at hr
  have he : P ((W b - W t) ⁻¹' Iio 0) = P ((W b - W t) ⁻¹' Ioi 0) := by
    calc
      _ = P ((W t - W b) ⁻¹' Iio 0) :=
        (hl.measure_eq (p := fun x => x < 0) measurableSet_Iio).trans
          (hr.measure_eq (p := fun x => x < 0) measurableSet_Iio).symm
      _ = _ := by congr 1; ext; simp [sub_neg, sub_pos]
  have hi' := (hi.measure_inter_preimage_eq_mul A (Iio 0) hA measurableSet_Iio).trans
    ((congrArg (P E * ·) he).trans
      (hi.measure_inter_preimage_eq_mul A (Ioi 0) hA measurableSet_Ioi).symm)
  simpa only [preimage_ofPred_eq, Iio, Ioi, Pi.sub_apply, sub_neg, sub_pos] using hi'

def near (W : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (c : ℝ → ℝ) (ε : ℝ)
    (F : Finset ℝ≥0) : Set Ω :=
  {ω | ∃ t ∈ F, |W t ω - c (W a ω)| < ε}

omit [IsProbabilityMeasure P] in
lemma near_null (h : IsPreBrownianReal W P) (hc : Measurable c)
    (a : ℝ≥0) (ε : ℝ) (F : Finset ℝ≥0) :
    NullMeasurableSet (near W a c ε F) P := by
  have he : near W a c ε F = ⋃ t ∈ F, {ω | |W t ω - c (W a ω)| < ε} := by
    ext; simp [near]
  rw [he]
  exact NullMeasurableSet.biUnion (Finset.countable_toSet F) fun t _ =>
    nullMeasurableSet_lt ((h.aemeasurable t).sub
      (hc.comp_aemeasurable (h.aemeasurable a))).abs aemeasurable_const

-- After a first visit to a small band on a finite grid, both directions are equally likely.
omit [IsProbabilityMeasure P] in
lemma first_balance (h : IsPreBrownianReal W P) (hc : Measurable c)
    {t : ℝ≥0} (hat : a ≤ t) (htb : t ≤ b) (ε : ℝ) (F : Finset ℝ≥0)
    (hF : ∀ s ∈ F, s < t) :
    let E := {ω | |W t ω - c (W a ω)| < ε} \ near W a c ε F
    P (E ∩ {ω | W b ω < W t ω}) = P (E ∩ {ω | W t ω < W b ω}) := by
  intro E
  let x (s : ℝ≥0) : Iic t := ⟨min s t, mem_Iic.mpr (min_le_right _ _)⟩
  let A : Set (Iic t → ℝ) := {f | |f (x t) - c (f (x a))| < ε} \
    ⋃ s ∈ F, {f | |f (x s) - c (f (x a))| < ε}
  have hm : MeasurableSet A := by
    apply MeasurableSet.diff
    · exact measurableSet_lt (by fun_prop) measurable_const
    · exact MeasurableSet.biUnion (Finset.countable_toSet F) fun s _ =>
        measurableSet_lt (by fun_prop) measurable_const
  have he : E = (fun ω (s : Iic t) => W s ω) ⁻¹' A := by
    ext ω
    have hh : ∀ s ∈ F, W (min s t) ω = W s ω :=
      fun s hs => by rw [min_eq_left (hF s hs).le]
    simp only [E, A, x, near, Set.mem_sdiff, mem_ofPred_eq, mem_preimage, mem_iUnion, exists_prop,
      min_self, min_eq_left hat]
    refine and_congr_right fun _ => not_congr ?_
    exact exists_congr fun s => and_congr_right fun hs => by rw [hh s hs]
  rw [he]
  exact balance h htb hm

omit [IsProbabilityMeasure P] in
lemma finite_bounds (h : IsPreBrownianReal W P) (hc : Measurable c)
    (ε : ℝ) (F : Finset ℝ≥0) (hF : ∀ s ∈ F, s ∈ Icc a b) :
    let Z := fun ω => W b ω - c (W a ω)
    let H := near W a c ε F
    P (H ∩ {ω | Z ω < -ε}) ≤ P (H ∩ {ω | -ε < Z ω}) ∧
    P (H ∩ {ω | ε < Z ω}) ≤ P (H ∩ {ω | Z ω < ε}) := by
  intro Z
  have hm : AEMeasurable Z P :=
    (h.aemeasurable b).sub (hc.comp_aemeasurable (h.aemeasurable a))
  induction F using Finset.induction_on_max with
  | empty => simp [near]
  | insert t F hmax ih =>
    have ht := hF t (Finset.mem_insert_self _ _)
    specialize ih fun s hs => hF s (Finset.mem_insert_of_mem hs)
    let E := {ω | |W t ω - c (W a ω)| < ε} \ near W a c ε F
    have hE : NullMeasurableSet E P :=
      (nullMeasurableSet_lt ((h.aemeasurable t).sub
        (hc.comp_aemeasurable (h.aemeasurable a))).abs aemeasurable_const).diff
        (near_null h hc a ε F)
    have split (D : Set Ω) (hD : NullMeasurableSet D P) :
        P (near W a c ε (insert t F) ∩ D) =
          P (near W a c ε F ∩ D) + P (E ∩ D) := by
      have he : near W a c ε (insert t F) ∩ D =
          (near W a c ε F ∩ D) ∪ (E ∩ D) := by
        ext ω
        have hmem : ω ∈ near W a c ε (insert t F) ↔
            |W t ω - c (W a ω)| < ε ∨ ω ∈ near W a c ε F := by
          simp [near]
        simp only [mem_inter_iff, mem_union, hmem, E, Set.mem_sdiff, mem_ofPred_eq]
        tauto
      rw [he, measure_union₀ (hE.inter hD)
        (disjoint_left.mpr fun _ hx hy => hy.1.2 hx.1).aedisjoint]
    have eq : P (E ∩ {ω | W b ω < W t ω}) = P (E ∩ {ω | W t ω < W b ω}) :=
      first_balance h hc ht.1 ht.2 ε F hmax
    have bd (ω : Ω) (he : ω ∈ E) := abs_lt.mp (show |W t ω - c (W a ω)| < ε from he.1)
    dsimp only
    rw [split _ (nullMeasurableSet_lt hm aemeasurable_const),
      split _ (nullMeasurableSet_lt aemeasurable_const hm),
      split _ (nullMeasurableSet_lt aemeasurable_const hm),
      split _ (nullMeasurableSet_lt hm aemeasurable_const)]
    constructor
    · refine add_le_add ih.1 (le_trans (measure_mono ?_) (eq.le.trans (measure_mono ?_)))
      · rintro ω ⟨he, hz⟩
        refine ⟨he, ?_⟩
        change W b ω - c (W a ω) < -ε at hz
        exact (sub_lt_sub_iff_right (c (W a ω))).mp (hz.trans (bd ω he).1)
      · rintro ω ⟨he, hz⟩
        exact ⟨he, (bd ω he).1.trans ((sub_lt_sub_iff_right (c (W a ω))).mpr hz)⟩
    · refine add_le_add ih.2 (le_trans (measure_mono ?_) (eq.ge.trans (measure_mono ?_)))
      · rintro ω ⟨he, hz⟩
        refine ⟨he, ?_⟩
        change ε < W b ω - c (W a ω) at hz
        exact (sub_lt_sub_iff_right (c (W a ω))).mp ((bd ω he).2.trans hz)
      · rintro ω ⟨he, hz⟩
        exact ⟨he, ((sub_lt_sub_iff_right (c (W a ω))).mpr hz).trans (bd ω he).2⟩

-- Passing to almost sure limits also works for sets in the completion.
lemma measure_limit {A : Set Ω} {S : ℕ → Set Ω}
    (hm : ∀ n, NullMeasurableSet (S n) P)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ S n ↔ ω ∈ A) :
    NullMeasurableSet A P ∧ Tendsto (fun n => P (S n)) atTop (𝓝 (P A)) := by
  choose T _ ht heq using fun n => (hm n).exists_measurable_superset_ae_eq
  have hh := ae_all_iff.mpr fun n => eventuallyEq_set.mp (heq n)
  let B := ⋃ n, ⋂ m ≥ n, T m
  have hb : MeasurableSet B :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ht m
  have hlim : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ T n ↔ ω ∈ A := by
    filter_upwards [he, hh] with ω hω hω'
    exact hω.mono fun n hn => (hω' n).trans hn
  have hab : B =ᵐ[P] A := by
    apply eventuallyEq_set.mpr
    filter_upwards [hlim] with ω hω
    obtain ⟨n, hn⟩ := eventually_atTop.1 hω
    simp only [B, mem_iUnion, mem_iInter]
    exact ⟨fun ⟨k, hk⟩ => (hn (max n k) (le_max_left _ _)).mp
      (hk _ (le_max_right _ _)), fun ha => ⟨n, fun m hnm => (hn m hnm).mpr ha⟩⟩
  refine ⟨hb.nullMeasurableSet.congr hab, ?_⟩
  have he' : (fun n => P (S n)) = fun n => P (T n) :=
    funext fun n => (measure_congr (heq n)).symm
  rw [he', ← measure_congr hab]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ hb ht
  filter_upwards [hlim, eventuallyEq_set.mp hab] with ω hω hba
  exact hω.mono fun n hn => hn.trans hba.symm

def band (W : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (c : ℝ → ℝ) (ε : ℝ) (d : ℕ → ℝ≥0) :=
  ⋃ n : ℕ, near W a c ε ((Finset.range n).image d)

omit [IsProbabilityMeasure P] in
lemma band_null (h : IsPreBrownianReal W P) (hc : Measurable c)
    (a : ℝ≥0) (ε : ℝ) (d : ℕ → ℝ≥0) :
    NullMeasurableSet (band W a c ε d) P :=
  NullMeasurableSet.iUnion fun _ => near_null h hc a ε _

omit [IsProbabilityMeasure P] in
lemma band_bounds (h : IsPreBrownianReal W P) (hc : Measurable c)
    (ε : ℝ) {d : ℕ → ℝ≥0} (hd : ∀ n, d n ∈ Icc a b) :
    let Z := fun ω => W b ω - c (W a ω)
    let H := band W a c ε d
    P (H ∩ {ω | Z ω < -ε}) ≤ P (H ∩ {ω | -ε < Z ω}) ∧
    P (H ∩ {ω | ε < Z ω}) ≤ P (H ∩ {ω | Z ω < ε}) := by
  let F := fun n => (Finset.range n).image d
  have hF (n : ℕ) : ∀ s ∈ F n, s ∈ Icc a b := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact hd i
  have step (U V : Set Ω)
      (hs : ∀ n, P (near W a c ε (F n) ∩ U) ≤ P (near W a c ε (F n) ∩ V)) :
      P (band W a c ε d ∩ U) ≤ P (band W a c ε d ∩ V) := by
    have mono (D : Set Ω) : Monotone (fun n => near W a c ε (F n) ∩ D) := by
      rintro i j hij ω ⟨⟨s, hs, hx⟩, hD⟩
      exact ⟨⟨s, Finset.image_mono d (Finset.range_mono hij) hs, hx⟩, hD⟩
    unfold band
    rw [iUnion_inter, iUnion_inter, (mono U).measure_iUnion, (mono V).measure_iUnion]
    exact iSup_mono hs
  exact ⟨step _ _ fun n => (finite_bounds h hc ε _ (hF n)).1,
    step _ _ fun n => (finite_bounds h hc ε _ (hF n)).2⟩

def hit (W : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (c : ℝ → ℝ) : Set Ω :=
  {ω | ∃ t ∈ Icc a b, W t ω = c (W a ω)}

noncomputable def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma rad_lim : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

-- Compactness excludes arbitrarily close approaches without an actual hit.
omit [MeasurableSpace Ω] in
lemma band_lim {d : ℕ → Icc a b} (hd : DenseRange d) (hab : a ≤ b)
    {ω : Ω} (hw : Continuous (fun t => W t ω)) (c : ℝ → ℝ) :
    ∀ᶠ n in atTop, ω ∈ band W a c (rad n) (fun i => d i) ↔ ω ∈ hit W a b c := by
  by_cases he : ω ∈ hit W a b c
  · obtain ⟨s, hs, hs'⟩ := he
    refine Eventually.of_forall fun n => iff_of_true ?_ ⟨s, hs, hs'⟩
    have ho : IsOpen {x : Icc a b | |W x ω - c (W a ω)| < rad n} :=
      isOpen_lt (((hw.comp continuous_subtype_val).sub continuous_const).abs) continuous_const
    have hr : 0 < rad n := by unfold rad; positivity
    obtain ⟨i, hi⟩ := hd.exists_mem_open ho ⟨⟨s, hs⟩, by
      change |W s ω - c (W a ω)| < rad n
      simpa only [hs', sub_self, abs_zero] using hr⟩
    exact mem_iUnion.mpr ⟨i + 1, d i, Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), rfl⟩, hi⟩
  · obtain ⟨s, hs, hs'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
      (f := fun t => |W t ω - c (W a ω)|) (hw.sub continuous_const).abs.continuousOn
    have hp : 0 < |W s ω - c (W a ω)| :=
      abs_pos.mpr (sub_ne_zero.mpr fun heq => he ⟨s, hs, heq⟩)
    filter_upwards [rad_lim.eventually (gt_mem_nhds hp)] with n hn
    refine iff_of_false ?_ he
    intro hmem
    obtain ⟨k, t, ht, ht'⟩ := mem_iUnion.mp hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact (not_lt.mpr (isMinOn_iff.mp hs' _ (d i).property)) (ht'.trans hn)

lemma rad_cmp {z : ℝ} (hz : z ≠ 0) :
    ∀ᶠ n in atTop, (z < -rad n ↔ z < 0) ∧ (-rad n < z ↔ 0 < z) ∧
      (rad n < z ↔ 0 < z) ∧ (z < rad n ↔ z < 0) := by
  filter_upwards [rad_lim.eventually (gt_mem_nhds (abs_pos.mpr hz))] with n hn
  change rad n < |z| at hn
  have hp : 0 < rad n := by unfold rad; positivity
  rcases hz.lt_or_gt with h | h
  · rw [abs_of_neg h] at hn
    repeat' constructor
    all_goals intro he; linarith
  · rw [abs_of_pos h] at hn
    repeat' constructor
    all_goals intro he; linarith

-- Reflection at a level determined at the starting time.
lemma reflection (h : IsBrownianReal W P) (hab : a < b) (hc : Measurable c) :
    NullMeasurableSet (hit W a b c) P ∧
    P (hit W a b c ∩ {ω | W b ω < c (W a ω)}) =
      P (hit W a b c ∩ {ω | c (W a ω) < W b ω}) := by
  let _ : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab.le⟩⟩
  let d := TopologicalSpace.denseSeq (Icc a b)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let B := fun n => band W a c (rad n) (fun i => d i)
  let Z := fun ω => W b ω - c (W a ω)
  have hp := h.toIsPreBrownianReal
  have hb (n : ℕ) : NullMeasurableSet (B n) P := band_null hp hc _ _ _
  have hz : AEMeasurable Z P := (hp.aemeasurable b).sub (hc.comp_aemeasurable (hp.aemeasurable a))
  have hlim : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ B n ↔ ω ∈ hit W a b c := by
    filter_upwards [h.cont] with ω hw using band_lim hd hab.le hw c
  have hn : ∀ᵐ ω ∂P, Z ω ≠ 0 := by
    filter_upwards [avoid_graph hp hab (c := fun x => c x - x) (by fun_prop)] with ω he
    exact sub_ne_zero.mpr fun heq => he (congrArg (· - W a ω) heq)
  have hcvg (f : ℕ → ℝ → Prop) (g : ℝ → Prop)
      (hf : ∀ n, NullMeasurableSet {ω | f n (Z ω)} P)
      (hg : ∀ z : ℝ, z ≠ 0 → ∀ᶠ n in atTop, f n z ↔ g z) :
      Tendsto (fun n => P (B n ∩ {ω | f n (Z ω)})) atTop
        (𝓝 (P (hit W a b c ∩ {ω | g (Z ω)}))) := by
    refine (measure_limit (fun n => (hb n).inter (hf n)) ?_).2
    filter_upwards [hlim, hn] with ω hw hw'
    filter_upwards [hw, hg (Z ω) hw'] with n he he'
    exact and_congr he he'
  have hl := hcvg (fun n z => z < -rad n) (· < 0)
    (fun _ => nullMeasurableSet_lt hz aemeasurable_const)
    (fun _ hx => (rad_cmp hx).mono fun _ h' => h'.1)
  have hr := hcvg (fun n z => -rad n < z) (0 < ·)
    (fun _ => nullMeasurableSet_lt aemeasurable_const hz)
    (fun _ hx => (rad_cmp hx).mono fun _ h' => h'.2.1)
  have hl' := hcvg (fun n z => z < rad n) (· < 0)
    (fun _ => nullMeasurableSet_lt hz aemeasurable_const)
    (fun _ hx => (rad_cmp hx).mono fun _ h' => h'.2.2.2)
  have hr' := hcvg (fun n z => rad n < z) (0 < ·)
    (fun _ => nullMeasurableSet_lt aemeasurable_const hz)
    (fun _ hx => (rad_cmp hx).mono fun _ h' => h'.2.2.1)
  have hh (n : ℕ) := band_bounds hp hc (rad n) (d := fun i => d i) (fun i => (d i).property)
  have heq := le_antisymm
    (le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n => (hh n).1))
    (le_of_tendsto_of_tendsto hr' hl' (Eventually.of_forall fun n => (hh n).2))
  exact ⟨(measure_limit hb hlim).1, by simpa only [Z, sub_neg, sub_pos] using heq⟩

-- The joint law of the starting value and increment is unchanged
-- by negating just the increment.
lemma tails (h : IsPreBrownianReal W P) (hab : a ≤ b) (hc : Measurable c) :
    P {ω | c (W a ω) < W b ω} =
    P {ω | W b ω - W a ω < -(c (W a ω) - W a ω)} := by
  have hi : IndepFun (W a) (W b - W a) P :=
    (past h hab).comp (measurable_pi_apply (⟨a, mem_Iic.mpr le_rfl⟩ : Iic a)) measurable_id
  have hi' : IndepFun (W a) (W a - W b) P := by
    have ht := hi.comp measurable_id (show Measurable (fun x : ℝ => -x) by fun_prop)
    simp only [Function.comp_def, id_eq, Pi.sub_apply, neg_sub] at ht
    exact ht
  have hl := h.hasLaw_sub b a
  have hr := h.hasLaw_sub a b
  rw [nndist_comm] at hr
  have hm : MeasurableSet {z : ℝ × ℝ | c z.1 - z.1 < z.2} :=
    measurableSet_lt (by fun_prop) measurable_snd
  have he := ((hi.hasLaw_prod (h.hasLaw_eval a) hl).measure_eq
    (p := fun z => c z.1 - z.1 < z.2) hm).trans
    ((hi'.hasLaw_prod (h.hasLaw_eval a) hr).measure_eq
      (p := fun z => c z.1 - z.1 < z.2) hm).symm
  simp only [Pi.sub_apply, sub_lt_sub_iff_right] at he
  refine he.trans ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  constructor <;> intro ht <;> linarith

def below (W : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (c : ℝ → ℝ) : Set Ω :=
  {ω | ∀ t ∈ Icc a b, W t ω < c (W a ω)}

lemma below_law (h : IsBrownianReal W P) (hab : a < b)
    (hc : Measurable c) (hle : ∀ x, x ≤ c x) :
    NullMeasurableSet (below W a b c) P ∧
    P (below W a b c) = P {ω | |W b ω - W a ω| < c (W a ω) - W a ω} := by
  let C := fun ω => c (W a ω)
  let L := {ω | W b ω < C ω}
  let R := {ω | C ω < W b ω}
  let S := below W a b c
  let H := hit W a b c
  have hp := h.toIsPreBrownianReal
  have hm : AEMeasurable C P := hc.comp_aemeasurable (hp.aemeasurable a)
  have hL : NullMeasurableSet L P := nullMeasurableSet_lt (hp.aemeasurable b) hm
  have hS : S ⊆ L := fun _ hs => hs b (right_mem_Icc.mpr hab.le)
  have hd : Disjoint S H := by
    apply disjoint_left.mpr
    rintro ω hs ⟨t, ht, eq⟩
    exact (hs t ht).ne eq
  have he : Hᶜ =ᵐ[P] S := by
    apply eventuallyEq_set.mpr
    filter_upwards [h.cont] with ω hw
    constructor
    · intro hno t ht
      by_contra! hge
      exact hno (intermediate_value_Icc ht.1 hw.continuousOn
        (show C ω ∈ Icc (W a ω) (W t ω) from ⟨hle _, hge⟩) |>.elim
          fun s hs => ⟨s, ⟨hs.1.1, hs.1.2.trans ht.2⟩, hs.2⟩)
    · exact fun hs hh => disjoint_left.mp hd hs hh
  obtain ⟨hH, hbalance⟩ := reflection h hab hc
  have hR : P (H ∩ R) = P R := by
    apply measure_congr
    apply eventuallyEq_set.mpr
    filter_upwards [h.cont] with ω hw
    exact ⟨And.right, fun hr => ⟨intermediate_value_Icc hab.le hw.continuousOn
      (show C ω ∈ Icc (W a ω) (W b ω) from ⟨hle _, le_of_lt hr⟩), hr⟩⟩
  have hsplit : P L = P S + P R := by
    have heq : L =ᵐ[P] (S ∪ (H ∩ L) : Set Ω) := by
      apply eventuallyEq_set.mpr
      filter_upwards [eventuallyEq_set.mp he] with ω hω
      change ω ∉ H ↔ ω ∈ S at hω
      exact ⟨fun hl => or_iff_not_imp_left.mpr fun hs =>
        ⟨Classical.byContradiction fun hh => hs (hω.mp hh), hl⟩, fun hm' => hm'.elim (fun hs => hS hs) And.right⟩
    rw [measure_congr heq, measure_union₀ (hH.inter hL) (hd.mono_right inter_subset_left).aedisjoint,
      show P (H ∩ L) = P (H ∩ R) from hbalance, hR]
  refine ⟨hH.compl.congr he, (ENNReal.add_left_inj (measure_ne_top P R)).mp ?_⟩
  rw [← hsplit]
  let D := fun ω => W b ω - W a ω
  let r := fun ω => C ω - W a ω
  let A := {ω | |D ω| < r ω}
  let B := {ω | D ω < -r ω}
  have hb : P R = P B := tails hp hab.le hc
  have mb : NullMeasurableSet B P := nullMeasurableSet_lt
    ((hp.aemeasurable b).sub (hp.aemeasurable a)) (hm.sub (hp.aemeasurable a)).neg
  have hab' : Disjoint A B := by
    apply disjoint_left.mpr
    intro ω ha hb'
    exact (not_lt.mpr (abs_lt.mp (show |D ω| < r ω from ha)).1.le) hb'
  have ha : L =ᵐ[P] (A ∪ B : Set Ω) := by
    apply eventuallyEq_set.mpr
    filter_upwards [avoid_graph hp hab (c := fun x => -(c x - x)) (by fun_prop)] with ω hx
    change D ω ≠ -r ω at hx
    have hpos : 0 ≤ r ω := sub_nonneg.mpr (hle _)
    change W b ω < C ω ↔ |D ω| < r ω ∨ D ω < -r ω
    rw [← sub_lt_sub_iff_right (W a ω)]
    change D ω < r ω ↔ |D ω| < r ω ∨ D ω < -r ω
    rw [abs_lt]
    rcases hx.lt_or_gt with hh | hh
    · exact iff_of_true (by linarith) (Or.inr hh)
    · simp [hh, not_lt.mpr hh.le]
  rw [measure_congr ha, measure_union₀ mb hab'.aedisjoint, hb]

-- With barrier max(W_a, 0), strict survival is exactly strict negativity.
lemma negative (h : IsBrownianReal W P) (hab : a < b) :
    NullMeasurableSet {ω | ∀ t ∈ Icc a b, W t ω < 0} P ∧
    P {ω | ∀ t ∈ Icc a b, W t ω < 0} = P {ω | |W b ω - W a ω| < -W a ω} := by
  have base := below_law h hab (c := fun x => max x 0) (by fun_prop) (fun _ => le_max_left _ _)
  have ha : below W a b (fun x => max x 0) = {ω | ∀ t ∈ Icc a b, W t ω < 0} := by
    ext ω
    constructor
    · intro hs t ht
      have hi : W a ω < max (W a ω) 0 := hs a (left_mem_Icc.mpr hab.le)
      have hn : W a ω < 0 := by simpa using hi
      simpa only [max_eq_right hn.le] using hs t ht
    · intro hs t ht
      exact (hs t ht).trans_le (le_max_right _ _)
  rw [ha] at base
  refine ⟨base.1, base.2.trans ?_⟩
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rcases le_total (W a ω) 0 with hn | hn
  · rw [max_eq_right hn, zero_sub]
  · rw [max_eq_left hn, sub_self]
    exact iff_of_false (not_lt.mpr (abs_nonneg _))
      (not_lt.mpr ((neg_nonpos.mpr hn).trans (abs_nonneg _)))

lemma no_zero (h : IsBrownianReal W P) (hab : a < b) :
    P {ω | ∀ t ∈ Icc a b, W t ω ≠ 0} = P {ω | |W b ω - W a ω| < |W a ω|} := by
  have hn := negative h hab
  have hp := negative h.neg hab
  simp only [Pi.neg_apply, neg_lt_zero, neg_sub_neg, neg_neg] at hp
  let N := {ω | ∀ t ∈ Icc a b, W t ω < 0}
  let U := {ω | ∀ t ∈ Icc a b, 0 < W t ω}
  have he : {ω | ∀ t ∈ Icc a b, W t ω ≠ 0} =ᵐ[P] (N ∪ U : Set Ω) := by
    apply eventuallyEq_set.mpr
    filter_upwards [h.cont] with ω hw
    constructor
    · intro hz
      rcases (hz a (left_mem_Icc.mpr hab.le)).lt_or_gt with ha | ha
      · left
        intro t ht
        by_contra! ht'
        obtain ⟨s, hs, heq⟩ := intermediate_value_Icc ht.1 hw.continuousOn
          (show (0 : ℝ) ∈ Icc (W a ω) (W t ω) from ⟨ha.le, ht'⟩)
        exact hz s ⟨hs.1, hs.2.trans ht.2⟩ heq
      · right
        intro t ht
        by_contra! ht'
        obtain ⟨s, hs, heq⟩ := intermediate_value_Icc' ht.1 hw.continuousOn
          (show (0 : ℝ) ∈ Icc (W t ω) (W a ω) from ⟨ht', ha.le⟩)
        exact hz s ⟨hs.1, hs.2.trans ht.2⟩ heq
    · rintro (hneg | hpos) t ht
      · exact (hneg t ht).ne
      · exact (hpos t ht).ne'
  have hd : Disjoint N U := by
    have ha := left_mem_Icc.mpr hab.le
    exact disjoint_left.mpr fun _ h₁ h₂ => (h₁ a ha).not_ge (h₂ a ha).le
  let B := {ω | |W b ω - W a ω| < -W a ω}
  let A := {ω | |W a ω - W b ω| < W a ω}
  have hb : {ω | |W b ω - W a ω| < |W a ω|} = B ∪ A := by
    ext ω
    simp only [B, A, mem_union, mem_ofPred_eq]
    rw [abs_sub_comm (W a ω), abs_eq_max_neg (a := W a ω), lt_max_iff, or_comm]
  have hd' : Disjoint B A := by
    apply disjoint_left.mpr
    intro ω h₁ h₂
    have h₃ : 0 < -W a ω := (abs_nonneg (W b ω - W a ω)).trans_lt h₁
    have h₄ : 0 < W a ω := (abs_nonneg (W a ω - W b ω)).trans_lt h₂
    exact (neg_pos.mp h₃).not_ge h₄.le
  have hm := h.toIsPreBrownianReal.aemeasurable
  have hA : NullMeasurableSet A P :=
    nullMeasurableSet_lt ((hm a).sub (hm b)).abs (hm a)
  rw [measure_congr he, measure_union₀ hp.1 hd.aedisjoint, hb,
    measure_union₀ hA hd'.aedisjoint]
  exact congrArg₂ (· + ·) hn.2 hp.2

lemma max_law (h : IsBrownianReal W P) (hab : a < b) :
    P {ω | sSup ((fun v => W (a + v) ω - W a ω) '' Icc 0 (b - a)) < |W a ω|} =
      P {ω | |W b ω - W a ω| < |W a ω|} := by
  have hh := (below_law h hab (c := fun x => x + |x|) (by fun_prop)
    (fun x => le_add_of_nonneg_right (abs_nonneg x))).2
  simp only [add_sub_cancel_left] at hh
  refine Eq.trans ?_ hh
  apply measure_congr
  apply eventuallyEq_set.mpr
  filter_upwards [h.cont] with ω hw
  let f := fun v => W (a + v) ω - W a ω
  have hf : Continuous f :=
    (hw.comp (continuous_const.add continuous_id)).sub continuous_const
  have hs : IsCompact (f '' Icc 0 (b - a)) := isCompact_Icc.image hf
  have hne : (f '' Icc 0 (b - a)).Nonempty :=
    (nonempty_Icc.mpr (show 0 ≤ b - a from zero_le)).image f
  change sSup (f '' Icc 0 (b - a)) < |W a ω| ↔ ∀ t ∈ Icc a b, W t ω < W a ω + |W a ω|
  constructor
  · intro hlt t ht
    have hmem : W t ω - W a ω ∈ f '' Icc 0 (b - a) :=
      ⟨t - a, ⟨zero_le, tsub_le_tsub_right ht.2 a⟩, by
        simp only [f, add_tsub_cancel_of_le ht.1]⟩
    have hl := (le_csSup hs.bddAbove hmem).trans_lt hlt
    linarith
  · intro hlt
    obtain ⟨v, hv, hv'⟩ := hs.sSup_mem hne
    rw [← hv']
    have ht : a + v ≤ b := (add_le_add_right hv.2 a).trans_eq (add_tsub_cancel_of_le hab.le)
    have hi := hlt (a + v) ⟨le_self_add, ht⟩
    dsimp [f]
    linarith

omit [IsProbabilityMeasure P] in
lemma scale {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (t : ℝ≥0) :
    HasLaw (fun ω => Real.sqrt ↑t * X ω) (gaussianReal 0 t) P := by
  have hs := gaussianReal_const_mul hX (Real.sqrt ↑t)
  have ht : NNReal.mk (Real.sqrt ↑t ^ 2) (sq_nonneg _) = t :=
    NNReal.eq (Real.sq_sqrt t.property)
  rw [mul_zero, mul_one, ht] at hs
  exact hs

lemma normal_comparison {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {X Y : Ω' → ℝ}
    (h : IsBrownianReal W P) (hab : a < b)
    (hx : HasLaw X (gaussianReal 0 1) Q) (hy : HasLaw Y (gaussianReal 0 1) Q)
    (hi : IndepFun X Y Q) :
    P {ω | |W b ω - W a ω| < |W a ω|} =
    Q {ω | Real.sqrt ↑(b - a) * |Y ω| ≤ Real.sqrt ↑a * |X ω|} := by
  have hw := h.toIsPreBrownianReal
  have hb : P {ω | |W b ω - W a ω| < |W a ω|} =
      P {ω | |W b ω - W a ω| ≤ |W a ω|} := by
    apply measure_congr
    apply eventuallyEq_set.mpr
    filter_upwards [avoid_graph hw hab (c := fun x => x) measurable_id,
      avoid_graph hw hab (c := fun x => -x) (by fun_prop)] with ω h₁ h₂
    exact ⟨fun ht => le_of_lt ht, fun he => lt_of_le_of_ne he fun heq =>
      (abs_eq_abs.mp heq).elim h₁ h₂⟩
  have hin := hi.comp (show Measurable (fun x : ℝ => Real.sqrt ↑a * x) by fun_prop)
    (show Measurable (fun y : ℝ => Real.sqrt ↑(b - a) * y) by fun_prop)
  have hxy := hin.hasLaw_prod (scale hx a) (scale hy (b - a))
  have hm : MeasurableSet {z : ℝ × ℝ | |z.2| ≤ |z.1|} :=
    measurableSet_le measurable_snd.abs measurable_fst.abs
  have he := ((joint hw hab.le).measure_eq (p := fun z => |z.2| ≤ |z.1|) hm).trans
    (hxy.measure_eq (p := fun z => |z.2| ≤ |z.1|) hm).symm
  refine hb.trans ?_
  simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using he

end Wiener

theorem OMA.solution : type_of% @OMA.S_mo_235103_c2.main := by
  intro Ω Ω' m m' P Q hP hQ W X Y a b h hab hx hy hi
  have hm := Wiener.max_law h hab
  exact ⟨(Wiener.no_zero h hab).trans hm.symm,
    hm.trans (Wiener.normal_comparison h hab hx hy hi)⟩
