import OMAStatements.S_arxiv_2602_18215_c2
import Mathlib

namespace NP26
open OMA.S_arxiv_2602_18215_c2 MeasureTheory Set Filter Topology

noncomputable def k (α t : ℝ) : ENNReal := ∫⁻ u : ℝ, K α (u, t)

lemma K_meas (α : ℝ) : Measurable (K α) := by
  unfold K
  fun_prop

lemma k_meas (α : ℝ) : Measurable (k α) := by
  unfold k
  exact Measurable.lintegral_prod_left' (f := K α) (K_meas α)

lemma k_even (α t : ℝ) : k α (-t) = k α t := by simp [k, K]

lemma k_anti {α s t : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (hst : s ≤ t) : k α t ≤ k α s := by
  refine lintegral_mono_ae ?_
  have : ∀ᵐ u : ℝ, u ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [this] with u hu
  have h1 : 0 < u ^ 2 := by positivity
  refine ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_) (by linarith))
  nlinarith

noncomputable def g (α s : ℝ) : ENNReal := ∫⁻ t in Ioi s, k α t

lemma g_meas (α : ℝ) : Measurable (g α) := by
  have : Antitone (g α) := fun s t h => lintegral_mono_set (Ioi_subset_Ioi h)
  exact this.measurable

/-- removing a set of measure at most `r` from the half line costs at most `(0, r)` -/
lemma bathtub {α : ℝ} (hα : 0 < α) {S : Set ℝ} (hS : MeasurableSet S) {r : ℝ} (hr : 0 ≤ r)
    (hv : volume (Ioi 0 ∩ S) ≤ ENNReal.ofReal r) : g α r ≤ ∫⁻ t in Ioi 0 \ S, k α t := by
  have hsplit : Ioi (0 : ℝ) \ S = (Ioi r \ S) ∪ (Ioc 0 r \ S) := by
    ext t; simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge r t with h | h
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨⟨h1, h⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨lt_of_le_of_lt hr h1, h2⟩
      · exact ⟨h1.1, h2⟩
  have hdisj : Disjoint (Ioi r \ S) (Ioc 0 r \ S) := by
    rw [Set.disjoint_left]; rintro t ⟨h1, _⟩ ⟨h2, _⟩
    exact absurd h2.2 (not_le.2 h1)
  rw [hsplit, lintegral_union (measurableSet_Ioc.diff hS) hdisj]
  have h1 : g α r = (∫⁻ t in Ioi r ∩ S, k α t) + ∫⁻ t in Ioi r \ S, k α t :=
    (lintegral_inter_add_sdiff (μ := volume) (fun t => k α t) (Ioi r) hS).symm
  have h2 : ∫⁻ t in Ioi r ∩ S, k α t ≤ k α r * volume (Ioi r ∩ S) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (measurableSet_Ioi.inter hS) fun t ht => k_anti hα hr (le_of_lt ht.1)
  have h3 : k α r * volume (Ioc 0 r \ S) ≤ ∫⁻ t in Ioc 0 r \ S, k α t := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (measurableSet_Ioc.diff hS) fun t ht => k_anti hα ht.1.1.le ht.1.2
  have h4 : volume (Ioi r ∩ S) ≤ volume (Ioc 0 r \ S) := by
    have a1 : volume (Ioc 0 r ∩ S) + volume (Ioi r ∩ S) = volume (Ioi 0 ∩ S) := by
      rw [← measure_union _ (measurableSet_Ioi.inter hS), ← union_inter_distrib_right,
        Ioc_union_Ioi_eq_Ioi hr]
      rw [Set.disjoint_left]; rintro t ⟨h1, _⟩ ⟨h2, _⟩
      exact absurd h1.2 (not_le.2 h2)
    have a2 : volume (Ioc 0 r ∩ S) + volume (Ioc 0 r \ S) = ENNReal.ofReal r := by
      rw [measure_inter_add_sdiff _ hS, Real.volume_Ioc, sub_zero]
    have a3 : volume (Ioc 0 r ∩ S) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (measure_mono (inter_subset_left : _ ⊆ Ioc (0 : ℝ) r))
    rw [← ENNReal.add_le_add_iff_left a3, a1, a2]
    exact hv
  rw [h1, add_comm]
  exact add_le_add le_rfl (h2.trans ((mul_le_mul_right h4 _).trans h3))

lemma shiftR (α x : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ y in A, k α (x - y) = ∫⁻ t in {t | x + t ∈ A}, k α t := by
  have hA' : MeasurableSet {t | x + t ∈ A} := (measurable_const_add x) hA
  rw [← lintegral_indicator hA, ← lintegral_indicator hA',
    ← lintegral_add_left_eq_self (μ := volume) _ x]
  refine lintegral_congr fun t => ?_
  by_cases h : x + t ∈ A
  · rw [indicator_of_mem h, indicator_of_mem (show t ∈ {t | x + t ∈ A} from h)]
    rw [show x - (x + t) = -t by ring, k_even]
  · rw [indicator_of_notMem h, indicator_of_notMem (show t ∉ {t | x + t ∈ A} from h)]

lemma shiftL (α x : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ y in A, k α (x - y) = ∫⁻ t in {t | x - t ∈ A}, k α t := by
  have hA' : MeasurableSet {t | x - t ∈ A} := (measurable_const_sub x) hA
  rw [← lintegral_indicator hA, ← lintegral_indicator hA',
    ← lintegral_sub_left_eq_self (μ := volume) _ x]
  refine lintegral_congr fun t => ?_
  by_cases h : x - t ∈ A
  · rw [indicator_of_mem h, indicator_of_mem (show t ∈ {t | x - t ∈ A} from h)]
    rw [show x - (x - t) = t by ring]
  · rw [indicator_of_notMem h, indicator_of_notMem (show t ∉ {t | x - t ∈ A} from h)]

lemma layers_compl (T : Set ℝ) : (layers T)ᶜ = univ ×ˢ Tᶜ := by ext z; simp [layers]
lemma layers_Ω (T : Set ℝ) : layers T ∩ Ω = Ioo (-Real.pi) Real.pi ×ˢ T := by
  ext z; simp [layers, Ω, and_comm]

lemma red (α : ℝ) {T : Set ℝ} (hT : MeasurableSet T) :
    perimeter α (layers T) = ENNReal.ofReal (2 * Real.pi) * ∫⁻ x in T, ∫⁻ y in Tᶜ, k α (x - y) := by
  have inner : ∀ x : ℝ × ℝ, ∫⁻ y in (layers T)ᶜ, K α (x - y) = ∫⁻ y in Tᶜ, k α (x.2 - y) := by
    intro x
    rw [layers_compl, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod_symm' (fun y => K α (x - y)) ((K_meas α).comp (measurable_const.sub measurable_id))]
    refine lintegral_congr fun b => ?_
    exact lintegral_sub_left_eq_self (fun u => K α (u, x.2 - b)) x.1
  have hm : Measurable fun b : ℝ => ∫⁻ y in Tᶜ, k α (b - y) :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => k α (p.1 - p.2))
      ((k_meas α).comp (measurable_fst.sub measurable_snd))
  unfold perimeter
  simp_rw [inner]
  rw [layers_Ω, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm' (fun x : ℝ × ℝ => ∫⁻ y in Tᶜ, k α (x.2 - y)) (hm.comp measurable_snd)]
  simp only [Function.comp_def, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [lintegral_mul_const _ hm, mul_comm]
  congr 2
  ring

/-- the measure of the part of `T` below `x` -/
noncomputable def F (T : Set ℝ) (x : ℝ) : ℝ := (volume (T ∩ Iic x)).toReal

lemma push {T : Set ℝ} (hT : MeasurableSet T) {m : ℝ} (hm : 0 ≤ m) (hv : volume T = ENNReal.ofReal m) :
    Measurable (F T) ∧ (volume.restrict T).map (F T) = volume.restrict (Ioo 0 m) := by
  have fin : ∀ x, volume (T ∩ Iic x) ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top (by rw [hv]; simp) (measure_mono inter_subset_left)
  have hF : ∀ x, volume (T ∩ Iic x) = ENNReal.ofReal (F T x) := fun x => (ENNReal.ofReal_toReal (fin x)).symm
  have mono : Monotone (F T) := fun x y h =>
    ENNReal.toReal_mono (fin y) (measure_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 h)))
  have lip : ∀ x y, x ≤ y → F T y ≤ F T x + (y - x) := by
    intro x y h
    have h1 : volume (T ∩ Iic y) ≤ volume (T ∩ Iic x) + volume (Ioc x y) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      rintro t ⟨a, b⟩
      rcases le_or_gt t x with h | h
      · exact Or.inl ⟨a, h⟩
      · exact Or.inr ⟨h, b⟩
    have h0 : 0 ≤ F T x := ENNReal.toReal_nonneg
    have h3 : 0 ≤ y - x := by linarith
    rw [hF, hF, Real.volume_Ioc, ← ENNReal.ofReal_add h0 h3] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg h0 h3)).1 h1
  have cont : Continuous (F T) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 (mono h)), abs_of_nonneg (sub_nonneg.2 h)]
      linarith [lip x y h]
    · rw [abs_of_nonneg (sub_nonneg.2 (mono h)), abs_of_nonneg (sub_nonneg.2 h)]
      linarith [lip y x h]
  haveI : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ, hv]; simp⟩
  have e : ∀ x, (volume.restrict T) (Iic x) = ENNReal.ofReal (F T x) := fun x => by
    rw [Measure.restrict_apply measurableSet_Iic, inter_comm, hF]
  have top : Tendsto (F T) atTop (𝓝 m) := by
    have := tendsto_measure_Iic_atTop (volume.restrict T)
    rw [Measure.restrict_apply_univ, hv] at this
    have h2 := (ENNReal.tendsto_toReal (by simp : ENNReal.ofReal m ≠ ⊤)).comp this
    rw [ENNReal.toReal_ofReal hm] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp, e, F, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have bot : Tendsto (F T) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (volume.restrict T) (Iic x)) atBot (𝓝 ((volume.restrict T) (⋂ x : ℝ, Iic x))) :=
      tendsto_measure_iInter_atBot (fun x => measurableSet_Iic.nullMeasurableSet)
        (fun x y h => Iic_subset_Iic.2 h) ⟨0, measure_ne_top _ _⟩
    have h0 : (⋂ x : ℝ, Iic x) = ∅ := by
      ext t; simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
      exact ⟨t - 1, by linarith⟩
    rw [h0, measure_empty] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine h2.congr fun x => ?_
    simp only [Function.comp, e, F, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have ivt : ∀ c, 0 < c → c < m → ∃ x, F T x = c := fun c h1 h2 =>
    mem_range_of_exists_le_of_exists_ge cont
      ((bot.eventually (eventually_le_nhds h1)).exists) ((top.eventually (eventually_ge_nhds h2)).exists)
  have le_m : ∀ x, F T x ≤ m := fun x => by
    have := measure_mono (μ := volume) (inter_subset_left : T ∩ Iic x ⊆ T)
    rw [hF, hv] at this
    exact (ENNReal.ofReal_le_ofReal_iff hm).1 this
  refine ⟨cont.measurable, ?_⟩
  haveI : IsFiniteMeasure ((volume.restrict T).map (F T)) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun c => ?_
  rw [Measure.map_apply cont.measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    Measure.restrict_apply (cont.measurable measurableSet_Iic)]
  rcases le_or_gt m c with hc | hc
  · have h1 : F T ⁻¹' Iic c ∩ T = T := inter_eq_right.2 fun x _ => (le_m x).trans hc
    have h2 : Iic c ∩ Ioo 0 m = Ioo 0 m := inter_eq_right.2 fun x hx => hx.2.le.trans hc
    rw [h1, h2, hv, Real.volume_Ioo, sub_zero]
  · have h2 : Iic c ∩ Ioo 0 m = Ioc 0 c := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
    rw [h2, Real.volume_Ioc, sub_zero]
    have up : ∀ c', 0 < c' → c < c' → c' < m → volume (F T ⁻¹' Iic c ∩ T) ≤ ENNReal.ofReal c' := by
      intro c' h0 h1 h3
      obtain ⟨x, hx⟩ := ivt c' h0 h3
      rw [← hx, ← hF]
      refine measure_mono ?_
      rintro t ⟨a, b⟩
      refine ⟨b, ?_⟩
      by_contra hcon
      have := mono (le_of_lt (not_le.1 hcon))
      have a' : F T t ≤ c := a
      linarith
    apply le_antisymm
    · by_cases hmc : 0 < m
      · refine ge_of_tendsto (f := fun c' : ℝ => ENNReal.ofReal c')
          (?_ : Tendsto _ (𝓝[>] (max c 0)) _) ?_
        · have : ENNReal.ofReal c = ENNReal.ofReal (max c 0) := by
            rcases le_total c 0 with h | h
            · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
            · rw [max_eq_left h]
          rw [this]
          exact (ENNReal.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (max_lt hc hmc)] with c' h
          exact up c' (lt_of_le_of_lt (le_max_right _ _) h.1) (lt_of_le_of_lt (le_max_left _ _) h.1) h.2
      · have : volume T = 0 := by rw [hv, ENNReal.ofReal_of_nonpos (not_lt.1 hmc)]
        rw [measure_mono_null inter_subset_right this]; exact zero_le
    · rcases le_or_gt c 0 with h0 | h0
      · rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
      · obtain ⟨x, hx⟩ := ivt c h0 hc
        have hx' := hF x
        rw [hx] at hx'
        rw [← hx']
        refine measure_mono ?_
        rintro t ⟨a, b⟩
        exact ⟨show F T t ≤ c from (mono b).trans hx.le, a⟩

noncomputable def G (α m s : ℝ) : ENNReal := g α s + g α (m - s)

lemma G_meas (α m : ℝ) : Measurable (G α m) :=
  (g_meas α).add ((g_meas α).comp (measurable_const_sub m))

lemma lower {α : ℝ} (hα : 0 < α) {T : Set ℝ} (hT : MeasurableSet T) {m : ℝ} (hm : 0 ≤ m)
    (hv : volume T = ENNReal.ofReal m) (x : ℝ) :
    G α m (F T x) ≤ ∫⁻ y in Tᶜ, k α (x - y) := by
  have fin : volume (T ∩ Iic x) ≠ ⊤ := ne_top_of_le_ne_top (by rw [hv]; simp) (measure_mono inter_subset_left)
  have hF : volume (T ∩ Iic x) = ENNReal.ofReal (F T x) := (ENNReal.ofReal_toReal fin).symm
  have hF0 : 0 ≤ F T x := ENNReal.toReal_nonneg
  have hsum : volume (T ∩ Iic x) + volume (T ∩ Ioi x) = ENNReal.ofReal m := by
    rw [← hv, ← measure_inter_add_sdiff T (measurableSet_Iic (a := x)), sdiff_eq, compl_Iic]
  have hle : F T x ≤ m := by
    rw [hF] at hsum
    exact (ENNReal.ofReal_le_ofReal_iff hm).1 (hsum ▸ le_self_add)
  have hF' : volume (T ∩ Ioi x) = ENNReal.ofReal (m - F T x) := by
    rw [hF] at hsum
    rw [ENNReal.ofReal_sub _ hF0, ← hsum, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  have sub : (Iio x \ T) ∪ (Ioi x \ T) ⊆ Tᶜ := by rintro t (h | h) <;> exact h.2
  refine le_trans ?_ (lintegral_mono_set sub)
  have hdisj : Disjoint (Iio x \ T) (Ioi x \ T) := by
    rw [Set.disjoint_left]; rintro t ⟨h1, _⟩ ⟨h2, _⟩; exact lt_asymm (show t < x from h1) h2
  rw [lintegral_union (measurableSet_Ioi.diff hT) hdisj]
  refine add_le_add ?_ ?_
  · rw [shiftL α x (measurableSet_Iio.diff hT)]
    have e : {t | x - t ∈ Iio x \ T} = Ioi 0 \ {t | x - t ∈ T} := by ext t; simp
    rw [e]
    have hS : MeasurableSet {t | x - t ∈ T} := (measurable_const_sub x) hT
    refine bathtub hα hS hF0 ?_
    have e2 : Ioi 0 ∩ {t | x - t ∈ T} = (fun t => x - t) ⁻¹' (T ∩ Iio x) := by
      ext t; simp [and_comm]
    rw [e2, (Measure.measurePreserving_sub_left volume x).measure_preimage (hT.inter measurableSet_Iio).nullMeasurableSet,
      ← hF]
    exact measure_mono (inter_subset_inter_right _ Iio_subset_Iic_self)
  · rw [shiftR α x (measurableSet_Ioi.diff hT)]
    have e : {t | x + t ∈ Ioi x \ T} = Ioi 0 \ {t | x + t ∈ T} := by ext t; simp
    rw [e]
    have hS : MeasurableSet {t | x + t ∈ T} := (measurable_const_add x) hT
    refine bathtub hα hS (sub_nonneg.2 hle) ?_
    have e2 : Ioi 0 ∩ {t | x + t ∈ T} = (fun t => x + t) ⁻¹' (T ∩ Ioi x) := by
      ext t; simp [and_comm]
    rw [e2, (measurePreserving_add_left volume x).measure_preimage (hT.inter measurableSet_Ioi).nullMeasurableSet,
      ← hF']

lemma upper (α m x : ℝ) :
    ∫⁻ y in (Ioo (-(m / 2)) (m / 2))ᶜ, k α (x - y) ≤ G α m (m / 2 + x) := by
  have e : (Ioo (-(m / 2)) (m / 2))ᶜ = Iic (-(m / 2)) ∪ Ici (m / 2) := by
    ext t; simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt, mem_union, mem_Iic, mem_Ici]
  rw [e]
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
  · rw [shiftL α x measurableSet_Iic]
    have : {t | x - t ∈ Iic (-(m / 2))} = Ici (m / 2 + x) := by
      ext t; simp only [mem_ofPred_eq, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    rw [this, setLIntegral_congr Ioi_ae_eq_Ici.symm]; rfl
  · rw [shiftR α x measurableSet_Ici]
    have : {t | x + t ∈ Ici (m / 2)} = Ici (m - (m / 2 + x)) := by
      ext t; simp only [mem_ofPred_eq, mem_Ici]; constructor <;> intro h <;> linarith
    rw [this, setLIntegral_congr Ioi_ae_eq_Ici.symm]; rfl

lemma band (α m : ℝ) : ∫⁻ x in Ioo (-(m / 2)) (m / 2), G α m (m / 2 + x) = ∫⁻ s in Ioo 0 m, G α m s := by
  have := (measurePreserving_add_left volume (m / 2)).setLIntegral_comp_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := m)) (G_meas α m)
  rw [← this]
  congr 2
  ext t; simp only [mem_Ioo, mem_preimage]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

end NP26

open NP26 OMA.S_arxiv_2602_18215_c2 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215_c2.main := by
  intro α hα _ m hm T hT hv
  constructor
  · rw [layers_Ω, layers_Ω, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, hv]
    simp only [Real.volume_Ioo]
    congr 2; ring
  · rw [red α hT, red α measurableSet_Ioo]
    refine mul_le_mul_right ?_ _
    obtain ⟨hFm, hp⟩ := push hT hm hv
    calc _ ≤ ∫⁻ x in Ioo (-(m / 2)) (m / 2), G α m (m / 2 + x) := lintegral_mono fun x => upper α m x
      _ = ∫⁻ s in Ioo 0 m, G α m s := band α m
      _ = ∫⁻ x in T, G α m (F T x) := by rw [← hp, lintegral_map (G_meas α m) hFm]
      _ ≤ _ := lintegral_mono fun x => lower hα hT hm hv x
