import OMAStatements.S_mo_149397_c2

open OMA.S_mo_149397_c2

namespace OMA.P_mo_149397_c2

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### Part 1: Parent deterministic inclusion -/

private lemma part1_parent (n : ℕ) (hn : 0 < n) (X : Fin n → ℝ) (t : ℝ)
    (h : t ≤ (∑ i, X i) / n) : ∃ i, t ≤ X i := by
  by_contra hlt
  push Not at hlt
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum : ∑ i : Fin n, X i < ∑ _ : Fin n, t :=
    Finset.sum_lt_sum_of_nonempty hne (fun i _ => hlt i)
  have hnt : ∑ _ : Fin n, t = (n : ℝ) * t := by simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul : (n : ℝ) * t ≤ ∑ i : Fin n, X i := by
    have := (le_div_iff₀ hnR).mp h
    linarith
  linarith

/-! ### Part 2: Union upper bounds and product lower bound -/

private lemma part2_union_prod {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P)
    (hId : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P)
    (μ x : ℝ) :
    P {ω | μ + x ≤ (∑ i, X i ω) / n} ≤ (n : ℝ≥0∞) * P {ω | μ + x ≤ X ⟨0, hn⟩ ω} ∧
    P {ω | μ + x < (∑ i, X i ω) / n} ≤ (n : ℝ≥0∞) * P {ω | μ + x < X ⟨0, hn⟩ ω} ∧
    (P {ω | x < X ⟨0, hn⟩ ω - μ}) ^ n ≤ P {ω | x < (∑ i, X i ω) / n - μ} := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · have hsub : {ω | μ + x ≤ (∑ i, X i ω) / n} ⊆ ⋃ i : Fin n, {ω | μ + x ≤ X i ω} := by
      intro ω hω
      obtain ⟨i, hi⟩ := part1_parent n hn (fun i => X i ω) (μ + x) hω
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    calc P {ω | μ + x ≤ (∑ i, X i ω) / n}
        ≤ P (⋃ i : Fin n, {ω | μ + x ≤ X i ω}) := measure_mono hsub
      _ ≤ ∑ i : Fin n, P {ω | μ + x ≤ X i ω} := measure_iUnion_fintype_le _ _
      _ = ∑ _ : Fin n, P {ω | μ + x ≤ X ⟨0, hn⟩ ω} := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (hId i).measure_mem_eq measurableSet_Ici
      _ = (n : ℝ≥0∞) * P {ω | μ + x ≤ X ⟨0, hn⟩ ω} := by simp
  · have hsub : {ω | μ + x < (∑ i, X i ω) / n} ⊆ ⋃ i : Fin n, {ω | μ + x < X i ω} := by
      intro ω hω
      by_contra h
      have hall : ∀ i : Fin n, X i ω ≤ μ + x :=
        fun i => not_lt.mp fun hlt => h (Set.mem_iUnion.mpr ⟨i, hlt⟩)
      have hsum : ∑ i : Fin n, X i ω ≤ (n : ℝ) * (μ + x) := by
        calc ∑ i : Fin n, X i ω ≤ ∑ _ : Fin n, (μ + x) :=
              Finset.sum_le_sum fun i _ => hall i
          _ = (n : ℝ) * (μ + x) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hle : (∑ i : Fin n, X i ω) / n ≤ μ + x := by
        rw [div_le_iff₀ hnR]; linarith
      exact not_lt_of_ge hle hω
    calc P {ω | μ + x < (∑ i, X i ω) / n}
        ≤ P (⋃ i : Fin n, {ω | μ + x < X i ω}) := measure_mono hsub
      _ ≤ ∑ i : Fin n, P {ω | μ + x < X i ω} := measure_iUnion_fintype_le _ _
      _ = ∑ _ : Fin n, P {ω | μ + x < X ⟨0, hn⟩ ω} := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (hId i).measure_mem_eq measurableSet_Ioi
      _ = (n : ℝ≥0∞) * P {ω | μ + x < X ⟨0, hn⟩ ω} := by simp
  · have hsub : (⋂ i : Fin n, (X i) ⁻¹' Set.Ioi (μ + x)) ⊆
        {ω | x < (∑ i, X i ω) / n - μ} := by
      intro ω hω
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hsum : ∑ _ : Fin n, (μ + x) < ∑ i : Fin n, X i ω :=
        Finset.sum_lt_sum_of_nonempty hne (fun i _ => by
          have := Set.mem_iInter.mp hω i
          simpa [Set.mem_Ioi] using this)
      have hnt : ∑ _ : Fin n, (μ + x) = (n : ℝ) * (μ + x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hnt] at hsum
      have hgt : μ + x < (∑ i : Fin n, X i ω) / n := by
        rw [lt_div_iff₀ hnR]; linarith
      change x < (∑ i : Fin n, X i ω) / n - μ
      linarith
    have hprod : P (⋂ i ∈ (Finset.univ : Finset (Fin n)), (X i) ⁻¹' Set.Ioi (μ + x)) =
        ∏ i : Fin n, P ((X i) ⁻¹' Set.Ioi (μ + x)) :=
      hInd.meas_biInter (fun i _ => ⟨Set.Ioi (μ + x), measurableSet_Ioi, rfl⟩)
    have hmeas_eq : ∀ i : Fin n, P ((X i) ⁻¹' Set.Ioi (μ + x)) = P {ω | x < X ⟨0, hn⟩ ω - μ} := by
      intro i
      have h1 : P ((X i) ⁻¹' Set.Ioi (μ + x)) = P ((X ⟨0, hn⟩) ⁻¹' Set.Ioi (μ + x)) :=
        (hId i).measure_mem_eq measurableSet_Ioi
      rw [h1]
      congr 1; ext ω; simp [lt_sub_iff_add_lt, add_comm]
    calc (P {ω | x < X ⟨0, hn⟩ ω - μ}) ^ n
        = ∏ _ : Fin n, P {ω | x < X ⟨0, hn⟩ ω - μ} := by simp
      _ = ∏ i : Fin n, P ((X i) ⁻¹' Set.Ioi (μ + x)) := by
          refine Finset.prod_congr rfl fun i _ => (hmeas_eq i).symm
      _ = P (⋂ i : Fin n, (X i) ⁻¹' Set.Ioi (μ + x)) := by simpa using hprod.symm
      _ ≤ P {ω | x < (∑ i, X i ω) / n - μ} := measure_mono hsub

/-! ### Part 3: Layer-cake tail-integral helpers and truncated Chebyshev -/

private lemma lintegral_Ioc_two_mul (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioc 0 a, ENNReal.ofReal (2 * t) = ENNReal.ofReal (a ^ 2) := by
  have hint : IntegrableOn (fun t : ℝ => 2 * t) (Set.Ioc 0 a) volume :=
    (continuous_const.mul continuous_id).integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 a)] (fun t : ℝ => 2 * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change 0 ≤ 2 * t; linarith [ht.1]
  have heq : ∫ t in Set.Ioc 0 a, 2 * t = a ^ 2 := by
    rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const_mul,
        integral_id]
    ring
  rw [← heq, ofReal_integral_eq_lintegral_ofReal hint hnn]

private lemma lintegral_sub_min_eq_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 < M) :
    ∫⁻ ω, ENNReal.ofReal (f ω - min (f ω) M) ∂P =
      ∫⁻ t in Set.Ioi M, P {ω | t < f ω} := by
  let g : Ω → ℝ → ℝ≥0∞ := fun ω t =>
    (Set.Ioi M).indicator (fun t => if t < f ω then (1 : ℝ≥0∞) else 0) t
  have hgm : Measurable (Function.uncurry g) := by
    have hset : MeasurableSet {p : Ω × ℝ | p.2 < f p.1} :=
      measurableSet_lt measurable_snd (hf.comp measurable_fst)
    have hset2 : MeasurableSet {p : Ω × ℝ | p.2 ∈ Set.Ioi M} :=
      measurableSet_Ioi.preimage measurable_snd
    have : Function.uncurry g =
        (Set.indicator {p : Ω × ℝ | p.2 ∈ Set.Ioi M}
          (Set.indicator {p : Ω × ℝ | p.2 < f p.1} (fun _ => (1 : ℝ≥0∞)))) := by
      ext ⟨ω, t⟩
      by_cases ht : t ∈ Set.Ioi M <;> by_cases hlt : t < f ω <;>
        simp only [Function.uncurry, g, Set.indicator_apply, Set.mem_setOf_eq, ht, hlt,
          ↓reduceIte]
    rw [this]
    exact (measurable_const.indicator hset).indicator hset2
  have hL : ∀ ω, ∫⁻ t, g ω t ∂volume = ENNReal.ofReal (f ω - min (f ω) M) := by
    intro ω
    have h1 : ∫⁻ t, g ω t ∂volume = ∫⁻ t in Set.Ioi M,
        (Set.Iio (f ω)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Set.Ioi M <;> by_cases hlt : t < f ω <;> simp [g, ht, hlt]
    rw [h1, lintegral_indicator measurableSet_Iio, setLIntegral_const, one_mul,
        Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo]
    by_cases hle : f ω ≤ M
    · rw [min_eq_left hle, sub_self, ENNReal.ofReal_zero]
      exact ENNReal.ofReal_of_nonpos (by linarith)
    · rw [min_eq_right (le_of_not_ge hle)]
  have hR : ∀ t, ∫⁻ ω, g ω t ∂P = (Set.Ioi M).indicator (fun t => P {ω | t < f ω}) t := by
    intro t
    by_cases ht : t ∈ Set.Ioi M
    · simp only [g, ht, Set.indicator_of_mem]
      have : (fun ω => if t < f ω then (1 : ℝ≥0∞) else 0) =
          ({ω | t < f ω}).indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext ω; by_cases hlt : t < f ω <;> simp [hlt]
      rw [this, lintegral_indicator (measurableSet_lt measurable_const hf),
          setLIntegral_const, one_mul]
    · simp [g, ht]
  calc ∫⁻ ω, ENNReal.ofReal (f ω - min (f ω) M) ∂P
      = ∫⁻ ω, ∫⁻ t, g ω t ∂volume ∂P := lintegral_congr fun ω => (hL ω).symm
    _ = ∫⁻ t, ∫⁻ ω, g ω t ∂P ∂volume := lintegral_lintegral_swap hgm.aemeasurable
    _ = ∫⁻ t, (Set.Ioi M).indicator (fun t => P {ω | t < f ω}) t ∂volume :=
        lintegral_congr hR
    _ = ∫⁻ t in Set.Ioi M, P {ω | t < f ω} := lintegral_indicator measurableSet_Ioi _

private lemma lintegral_min_sq_eq_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) (hf : Measurable f)
    (hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω) (M : ℝ) (hM : 0 < M) :
    ∫⁻ ω, ENNReal.ofReal ((min (f ω) M) ^ 2) ∂P =
      ∫⁻ t in Set.Ioc 0 M, ENNReal.ofReal (2 * t) * P {ω | t < f ω} := by
  let g : Ω → ℝ → ℝ≥0∞ := fun ω t =>
    (Set.Ioc 0 M).indicator (fun t => if t < f ω then ENNReal.ofReal (2 * t) else 0) t
  have hgm : Measurable (Function.uncurry g) := by
    have hset : MeasurableSet {p : Ω × ℝ | p.2 < f p.1} :=
      measurableSet_lt measurable_snd (hf.comp measurable_fst)
    have hset2 : MeasurableSet {p : Ω × ℝ | p.2 ∈ Set.Ioc 0 M} :=
      measurableSet_Ioc.preimage measurable_snd
    have hbase : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (2 * p.2)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)
    have : Function.uncurry g =
        (Set.indicator {p : Ω × ℝ | p.2 ∈ Set.Ioc 0 M}
          (Set.indicator {p : Ω × ℝ | p.2 < f p.1} (fun p => ENNReal.ofReal (2 * p.2)))) := by
      ext ⟨ω, t⟩
      by_cases ht : t ∈ Set.Ioc 0 M <;> by_cases hlt : t < f ω <;>
        simp only [Function.uncurry, g, Set.indicator_apply, Set.mem_setOf_eq, ht, hlt,
          ↓reduceIte]
    rw [this]
    exact (hbase.indicator hset).indicator hset2
  have hL : ∀ᵐ ω ∂P, ∫⁻ t, g ω t ∂volume = ENNReal.ofReal ((min (f ω) M) ^ 2) := by
    filter_upwards [hf_nn] with ω hω
    have h1 : ∫⁻ t, g ω t ∂volume = ∫⁻ t in Set.Ioo 0 (min (f ω) M), ENNReal.ofReal (2 * t) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae ?_
      have hneM : ∀ᵐ t : ℝ ∂volume, t ≠ M := by
        rw [ae_iff]; simp
      filter_upwards [hneM] with t hne
      by_cases h0 : 0 < t
      · by_cases hle : t < min (f ω) M
        · have ht1 : t ∈ Set.Ioc 0 M := ⟨h0, le_of_lt (lt_of_lt_of_le hle (min_le_right _ _))⟩
          have ht2 : t < f ω := lt_of_lt_of_le hle (min_le_left _ _)
          simp [g, ht1, ht2, h0, hle]
        · have hnot : ¬ (t ∈ Set.Ioc 0 M ∧ t < f ω) := fun ⟨ht1, ht2⟩ =>
            hle (lt_min ht2 (lt_of_le_of_ne ht1.2 hne))
          by_cases ht1 : t ∈ Set.Ioc 0 M
          · have ht2 : ¬ t < f ω := fun hlt => hnot ⟨ht1, hlt⟩
            simp [g, ht1, ht2, h0, hle]
          · simp [g, ht1, h0, hle]
      · simp [g, h0]
    have h_ae : (volume.restrict (Set.Ioo 0 (min (f ω) M))) =
        volume.restrict (Set.Ioc 0 (min (f ω) M)) := Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [h1, h_ae, lintegral_Ioc_two_mul _ (le_min hω (le_of_lt hM))]
  have hR : ∀ t, ∫⁻ ω, g ω t ∂P =
      (Set.Ioc 0 M).indicator (fun t => ENNReal.ofReal (2 * t) * P {ω | t < f ω}) t := by
    intro t
    by_cases ht : t ∈ Set.Ioc 0 M
    · simp only [g, ht, Set.indicator_of_mem]
      have : (fun ω => if t < f ω then ENNReal.ofReal (2 * t) else 0) =
          ({ω | t < f ω}).indicator (fun _ => ENNReal.ofReal (2 * t)) := by
        ext ω; by_cases hlt : t < f ω <;> simp [hlt]
      rw [this, lintegral_indicator (measurableSet_lt measurable_const hf), setLIntegral_const]
    · simp [g, ht]
  calc ∫⁻ ω, ENNReal.ofReal ((min (f ω) M) ^ 2) ∂P
      = ∫⁻ ω, ∫⁻ t, g ω t ∂volume ∂P := lintegral_congr_ae (hL.mono fun _ h => h.symm)
    _ = ∫⁻ t, ∫⁻ ω, g ω t ∂P ∂volume := lintegral_lintegral_swap hgm.aemeasurable
    _ = ∫⁻ t, (Set.Ioc 0 M).indicator (fun t => ENNReal.ofReal (2 * t) * P {ω | t < f ω}) t ∂volume :=
        lintegral_congr hR
    _ = ∫⁻ t in Set.Ioc 0 M, ENNReal.ofReal (2 * t) * P {ω | t < f ω} :=
        lintegral_indicator measurableSet_Ioc _

private lemma lintegral_ind_sq_eq_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) (hf : Measurable f)
    (hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω) (M : ℝ) (hM : 0 < M) :
    ∫⁻ ω in {ω | f ω ≤ M}, ENNReal.ofReal ((f ω) ^ 2) ∂P =
      ∫⁻ t in Set.Ioc 0 M, ENNReal.ofReal (2 * t) * P {ω | t < f ω ∧ f ω ≤ M} := by
  let g : Ω → ℝ → ℝ≥0∞ := fun ω t =>
    (Set.Ioc 0 M).indicator
      (fun t => if t < f ω ∧ f ω ≤ M then ENNReal.ofReal (2 * t) else 0) t
  have hgm : Measurable (Function.uncurry g) := by
    have hset : MeasurableSet {p : Ω × ℝ | p.2 < f p.1 ∧ f p.1 ≤ M} :=
      (measurableSet_lt measurable_snd (hf.comp measurable_fst)).inter
        (measurableSet_Iic.preimage (hf.comp measurable_fst))
    have hset2 : MeasurableSet {p : Ω × ℝ | p.2 ∈ Set.Ioc 0 M} :=
      measurableSet_Ioc.preimage measurable_snd
    have hbase : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (2 * p.2)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)
    have : Function.uncurry g =
        (Set.indicator {p : Ω × ℝ | p.2 ∈ Set.Ioc 0 M}
          (Set.indicator {p : Ω × ℝ | p.2 < f p.1 ∧ f p.1 ≤ M}
            (fun p => ENNReal.ofReal (2 * p.2)))) := by
      ext ⟨ω, t⟩
      by_cases ht : t ∈ Set.Ioc 0 M <;> by_cases hlt : t < f ω ∧ f ω ≤ M <;>
        simp only [Function.uncurry, g, Set.indicator_apply, Set.mem_setOf_eq, ht, hlt,
          ↓reduceIte]
    rw [this]
    exact (hbase.indicator hset).indicator hset2
  have hL : ∀ᵐ ω ∂P, ∫⁻ t, g ω t ∂volume =
      ({ω | f ω ≤ M}).indicator (fun ω => ENNReal.ofReal ((f ω) ^ 2)) ω := by
    filter_upwards [hf_nn] with ω hω
    by_cases hleM : f ω ≤ M
    · simp only [Set.mem_setOf_eq, hleM, Set.indicator_of_mem]
      have h1 : ∫⁻ t, g ω t ∂volume = ∫⁻ t in Set.Ioo 0 (f ω), ENNReal.ofReal (2 * t) := by
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun t => ?_
        by_cases h0 : 0 < t
        · by_cases hlt : t < f ω
          · have htM : t ∈ Set.Ioc 0 M := ⟨h0, le_trans (le_of_lt hlt) hleM⟩
            simp [g, htM, hlt, hleM, h0]
          · simp [g, hlt, h0]
        · simp [g, h0]
      have h_ae : volume.restrict (Set.Ioo 0 (f ω)) = volume.restrict (Set.Ioc 0 (f ω)) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc
      rw [h1, h_ae, lintegral_Ioc_two_mul _ hω]
    · simp [g, hleM]
  have hR : ∀ t, ∫⁻ ω, g ω t ∂P =
      (Set.Ioc 0 M).indicator (fun t => ENNReal.ofReal (2 * t) * P {ω | t < f ω ∧ f ω ≤ M}) t := by
    intro t
    by_cases ht : t ∈ Set.Ioc 0 M
    · simp only [g, ht, Set.indicator_of_mem]
      have hset : MeasurableSet {ω | t < f ω ∧ f ω ≤ M} :=
        (measurableSet_lt measurable_const hf).inter (measurableSet_Iic.preimage hf)
      have : (fun ω => if t < f ω ∧ f ω ≤ M then ENNReal.ofReal (2 * t) else 0) =
          ({ω | t < f ω ∧ f ω ≤ M}).indicator (fun _ => ENNReal.ofReal (2 * t)) := by
        ext ω; by_cases hlt : t < f ω ∧ f ω ≤ M <;> simp [hlt]
      rw [this, lintegral_indicator hset, setLIntegral_const]
    · simp [g, ht]
  calc ∫⁻ ω in {ω | f ω ≤ M}, ENNReal.ofReal ((f ω) ^ 2) ∂P
      = ∫⁻ ω, ({ω | f ω ≤ M}).indicator (fun ω => ENNReal.ofReal ((f ω) ^ 2)) ω ∂P :=
        (lintegral_indicator (measurableSet_Iic.preimage hf) _).symm
    _ = ∫⁻ ω, ∫⁻ t, g ω t ∂volume ∂P := lintegral_congr_ae (hL.mono fun _ h => h.symm)
    _ = ∫⁻ t, ∫⁻ ω, g ω t ∂P ∂volume := lintegral_lintegral_swap hgm.aemeasurable
    _ = ∫⁻ t, (Set.Ioc 0 M).indicator
          (fun t => ENNReal.ofReal (2 * t) * P {ω | t < f ω ∧ f ω ≤ M}) t ∂volume :=
        lintegral_congr hR
    _ = ∫⁻ t in Set.Ioc 0 M, ENNReal.ofReal (2 * t) * P {ω | t < f ω ∧ f ω ≤ M} :=
        lintegral_indicator measurableSet_Ioc _

private lemma truncated_chebyshev_core {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P)
    (hId : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ X ⟨0, hn⟩ ω)
    (hInt : Integrable (X ⟨0, hn⟩) P)
    (M x : ℝ) (hM : 0 < M) (hx : 0 < x)
    (g : ℝ → ℝ) (hg : Measurable g) (hg_id : ∀ u, u ≤ M → g u = u)
    (hg_bd : ∀ u, 0 ≤ u → 0 ≤ g u ∧ g u ≤ M)
    (hδ_lt : (∫ ω, X ⟨0, hn⟩ ω ∂P) - (∫ ω, g (X ⟨0, hn⟩ ω) ∂P) < x) :
    P {ω | x ≤ |(∑ i, X i ω) / n - ∫ ω, X ⟨0, hn⟩ ω ∂P|} ≤
      ENNReal.ofReal ((n : ℝ) * tailProb P (X ⟨0, hn⟩) M +
        (∫ ω, (g (X ⟨0, hn⟩ ω)) ^ 2 ∂P) /
          ((n : ℝ) * (x - ((∫ ω, X ⟨0, hn⟩ ω ∂P) - ∫ ω, g (X ⟨0, hn⟩ ω) ∂P)) ^ 2)) := by
  let Y : Fin n → Ω → ℝ := fun i ω => g (X i ω)
  let μ := ∫ ω, X ⟨0, hn⟩ ω ∂P
  let μM := ∫ ω, Y ⟨0, hn⟩ ω ∂P
  let δ := μ - μM
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hY_meas : ∀ i, Measurable (Y i) := fun i => hg.comp (hmeas i)
  have hY_Ind : iIndepFun Y P := hInd.comp (fun _ => g) (fun _ => hg)
  have hY_Id : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) P P := fun i => (hId i).comp hg
  have hY_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ Y i ω ∧ Y i ω ≤ M := by
    intro i
    have hnn_i : ∀ᵐ ω ∂P, 0 ≤ X i ω := by
      have : P {ω | X i ω < 0} = P {ω | X ⟨0, hn⟩ ω < 0} :=
        (hId i).measure_mem_eq measurableSet_Iio
      have h0 : P {ω | X ⟨0, hn⟩ ω < 0} = 0 := by
        simpa [ae_iff, not_le] using hnn
      simpa [ae_iff, not_le] using this.trans h0
    filter_upwards [hnn_i] with ω hω
    exact hg_bd (X i ω) hω
  have hY_L2 : ∀ i, MemLp (Y i) 2 P := fun i =>
    MemLp.of_bound (hY_meas i).aestronglyMeasurable M
      ((hY_nn i).mono fun ω hω => by rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  have havg_L2 : MemLp (fun ω => (∑ i : Fin n, Y i ω) / n) 2 P := by
    have hsum_L2 : MemLp (fun ω => ∑ i : Fin n, Y i ω) 2 P :=
      memLp_finset_sum Finset.univ (fun i _ => hY_L2 i)
    simpa [div_eq_inv_mul] using hsum_L2.const_mul ((n : ℝ)⁻¹)
  have havg_mean : ∫ ω, (∑ i : Fin n, Y i ω) / n ∂P = μM := by
    rw [integral_div, integral_finset_sum Finset.univ (fun i _ => (hY_L2 i).integrable one_le_two)]
    have : ∑ i : Fin n, ∫ ω, Y i ω ∂P = ∑ _ : Fin n, μM :=
      Finset.sum_congr rfl fun i _ => (hY_Id i).integral_eq
    rw [this]; simp [ne_of_gt hnR]
  have hvar_sum : variance (fun ω => ∑ i : Fin n, Y i ω) P =
      (n : ℝ) * variance (Y ⟨0, hn⟩) P := by
    rw [show (fun ω => ∑ i : Fin n, Y i ω) = ∑ i : Fin n, Y i by ext ω; simp]
    rw [IndepFun.variance_sum (fun i _ => hY_L2 i) (fun i _ j _ hij => hY_Ind.indepFun hij)]
    have : ∑ i : Fin n, variance (Y i) P = ∑ _ : Fin n, variance (Y ⟨0, hn⟩) P :=
      Finset.sum_congr rfl fun i _ => (hY_Id i).variance_eq
    rw [this]; simp
  have hvar_avg : variance (fun ω => (∑ i : Fin n, Y i ω) / n) P =
      variance (Y ⟨0, hn⟩) P / n := by
    have heq : (fun ω => (∑ i : Fin n, Y i ω) / n) = fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω := by
      ext ω; ring
    rw [heq, variance_const_mul, hvar_sum]
    field_simp [ne_of_gt hnR]
  have hvar_le : variance (Y ⟨0, hn⟩) P ≤ ∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P :=
    variance_le_expectation_sq (hY_meas ⟨0, hn⟩).aestronglyMeasurable
  have hcheb : P {ω | x - δ ≤ |(∑ i : Fin n, Y i ω) / n - μM|} ≤
      ENNReal.ofReal ((∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P) / ((n : ℝ) * (x - δ) ^ 2)) := by
    have hc : 0 < x - δ := by linarith
    have h1 := meas_ge_le_variance_div_sq havg_L2 hc
    rw [havg_mean, hvar_avg] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpos : 0 < (n : ℝ) * (x - δ) ^ 2 := mul_pos hnR (sq_pos_of_pos hc)
    rw [div_div]
    exact div_le_div_of_nonneg_right hvar_le (le_of_lt hpos)
  have hδ_nn : 0 ≤ δ := by
    have hle : ∀ᵐ ω ∂P, Y ⟨0, hn⟩ ω ≤ X ⟨0, hn⟩ ω := by
      filter_upwards [hnn] with ω hω
      by_cases hMω : X ⟨0, hn⟩ ω ≤ M
      · rw [show Y ⟨0, hn⟩ ω = g (X ⟨0, hn⟩ ω) from rfl, hg_id _ hMω]
      · have hbd := (hg_bd (X ⟨0, hn⟩ ω) hω).2
        linarith
    have hile : μM ≤ μ := integral_mono_ae ((hY_L2 ⟨0, hn⟩).integrable one_le_two) hInt hle
    linarith
  have hsub : {ω | x ≤ |(∑ i, X i ω) / n - μ|} ⊆
      (⋃ i : Fin n, {ω | M < X i ω}) ∪ {ω | x - δ ≤ |(∑ i, Y i ω) / n - μM|} := by
    intro ω hω
    by_cases hbig : ∃ i : Fin n, M < X i ω
    · exact Or.inl (Set.mem_iUnion.mpr hbig)
    · push Not at hbig
      refine Or.inr ?_
      have heq : ∑ i : Fin n, X i ω = ∑ i : Fin n, Y i ω :=
        Finset.sum_congr rfl fun i _ => (hg_id (X i ω) (hbig i)).symm
      change x ≤ |(∑ i : Fin n, X i ω) / n - μ| at hω
      rw [heq] at hω
      have htri : |(∑ i, Y i ω) / n - μ| ≤ |(∑ i, Y i ω) / n - μM| + |μM - μ| := by
        simpa [sub_add_sub_cancel] using abs_add_le ((∑ i, Y i ω) / n - μM) (μM - μ)
      have habsδ : |μM - μ| = δ := by rw [abs_sub_comm, abs_of_nonneg hδ_nn]
      simp only [Set.mem_setOf_eq] at hω ⊢
      linarith
  have hbad : P (⋃ i : Fin n, {ω | M < X i ω}) ≤ ENNReal.ofReal ((n : ℝ) * tailProb P (X ⟨0, hn⟩) M) := by
    calc P (⋃ i : Fin n, {ω | M < X i ω})
        ≤ ∑ i : Fin n, P {ω | M < X i ω} := measure_iUnion_fintype_le _ _
      _ = ∑ _ : Fin n, P {ω | M < X ⟨0, hn⟩ ω} :=
          Finset.sum_congr rfl fun i _ => (hId i).measure_mem_eq measurableSet_Ioi
      _ = (n : ℝ≥0∞) * P {ω | M < X ⟨0, hn⟩ ω} := by simp
      _ = ENNReal.ofReal ((n : ℝ) * tailProb P (X ⟨0, hn⟩) M) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
              tailProb, ENNReal.ofReal_toReal (measure_ne_top P _)]
  calc P {ω | x ≤ |(∑ i, X i ω) / n - μ|}
      ≤ P ((⋃ i : Fin n, {ω | M < X i ω}) ∪ {ω | x - δ ≤ |(∑ i, Y i ω) / n - μM|}) :=
        measure_mono hsub
    _ ≤ P (⋃ i : Fin n, {ω | M < X i ω}) + P {ω | x - δ ≤ |(∑ i, Y i ω) / n - μM|} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal ((n : ℝ) * tailProb P (X ⟨0, hn⟩) M) +
        ENNReal.ofReal ((∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P) / ((n : ℝ) * (x - δ) ^ 2)) :=
        add_le_add hbad hcheb
    _ = ENNReal.ofReal ((n : ℝ) * tailProb P (X ⟨0, hn⟩) M +
          (∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P) / ((n : ℝ) * (x - δ) ^ 2)) :=
        (ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)
          (div_nonneg (integral_nonneg fun ω => sq_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)))).symm

private lemma part3a_cap {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P)
    (hId : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ X ⟨0, hn⟩ ω)
    (hInt : Integrable (X ⟨0, hn⟩) P)
    (M x : ℝ) (hM : 0 < M) (hx : 0 < x) :
    let μ := ∫ ω, X ⟨0, hn⟩ ω ∂P
    let tail := tailProb P (X ⟨0, hn⟩)
    let δ := ∫ t in Set.Ioi M, tail t
    let m2 := ∫ t in Set.Ioc 0 M, 2 * t * tail t
    δ = μ - ∫ ω, min (X ⟨0, hn⟩ ω) M ∂P ∧
    m2 = ∫ ω, (min (X ⟨0, hn⟩ ω) M) ^ 2 ∂P ∧
    (δ < x →
      P {ω | x ≤ |(∑ i, X i ω) / n - μ|} ≤
        ENNReal.ofReal ((n : ℝ) * tail M + m2 / ((n : ℝ) * (x - δ) ^ 2))) := by
  intro μ tail δ m2
  have hmin_meas : Measurable (fun ω => min (X ⟨0, hn⟩ ω) M) :=
    (hmeas ⟨0, hn⟩).min measurable_const
  have hmin_int : Integrable (fun ω => min (X ⟨0, hn⟩ ω) M) P :=
    Integrable.of_bound hmin_meas.aestronglyMeasurable M
      (hnn.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hω (le_of_lt hM))]; exact min_le_right _ _)
  have hδ_eq : δ = μ - ∫ ω, min (X ⟨0, hn⟩ ω) M ∂P := by
    have hsub_int : Integrable (fun ω => X ⟨0, hn⟩ ω - min (X ⟨0, hn⟩ ω) M) P := hInt.sub hmin_int
    have hsub_nn : 0 ≤ᵐ[P] fun ω => X ⟨0, hn⟩ ω - min (X ⟨0, hn⟩ ω) M :=
      Filter.Eventually.of_forall fun ω => sub_nonneg.mpr (min_le_left _ _)
    have hl := lintegral_sub_min_eq_tail P (X ⟨0, hn⟩) (hmeas ⟨0, hn⟩) M hM
    have hL : ENNReal.ofReal (μ - ∫ ω, min (X ⟨0, hn⟩ ω) M ∂P) =
        ∫⁻ ω, ENNReal.ofReal (X ⟨0, hn⟩ ω - min (X ⟨0, hn⟩ ω) M) ∂P := by
      rw [← integral_sub hInt hmin_int, ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn]
    have hfin : ∫⁻ t in Set.Ioi M, P {ω | t < X ⟨0, hn⟩ ω} ≠ ⊤ := by
      rw [← hl, ← hL]; exact ENNReal.ofReal_ne_top
    have htail_eq : δ = (∫⁻ t in Set.Ioi M, P {ω | t < X ⟨0, hn⟩ ω}).toReal := by
      dsimp only [δ, tail, tailProb]
      have hanti : Antitone (fun t : ℝ => P {ω | t < X ⟨0, hn⟩ ω}) :=
        fun a b hab => measure_mono fun ω hω => lt_of_le_of_lt hab hω
      exact integral_toReal hanti.measurable.aemeasurable
        (ae_of_all _ fun t => measure_lt_top P _)
    have hsub_nn' : 0 ≤ μ - ∫ ω, min (X ⟨0, hn⟩ ω) M ∂P := by
      rw [← integral_sub hInt hmin_int]
      exact integral_nonneg fun ω => sub_nonneg.mpr (min_le_left _ _)
    rw [htail_eq, ← hl, ← hL, ENNReal.toReal_ofReal hsub_nn']
  have hm2_eq : m2 = ∫ ω, (min (X ⟨0, hn⟩ ω) M) ^ 2 ∂P := by
    have hsq_int : Integrable (fun ω => (min (X ⟨0, hn⟩ ω) M) ^ 2) P :=
      Integrable.of_bound (hmin_meas.pow_const 2).aestronglyMeasurable (M ^ 2)
        (hnn.mono fun ω hω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [le_min hω (le_of_lt hM)]) (min_le_right _ _))
    have hl := lintegral_min_sq_eq_tail P (X ⟨0, hn⟩) (hmeas ⟨0, hn⟩) hnn M hM
    have hL : ENNReal.ofReal (∫ ω, (min (X ⟨0, hn⟩ ω) M) ^ 2 ∂P) =
        ∫⁻ ω, ENNReal.ofReal ((min (X ⟨0, hn⟩ ω) M) ^ 2) ∂P :=
      ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun ω => sq_nonneg _)
    have hm_tail : Measurable (fun t : ℝ => ENNReal.ofReal (2 * t) * P {ω | t < X ⟨0, hn⟩ ω}) := by
      have hanti : Antitone (fun t : ℝ => P {ω | t < X ⟨0, hn⟩ ω}) :=
        fun a b hab => measure_mono fun ω hω => lt_of_le_of_lt hab hω
      exact (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)).mul hanti.measurable
    have hm2_eq' : m2 = (∫⁻ t in Set.Ioc 0 M, ENNReal.ofReal (2 * t) * P {ω | t < X ⟨0, hn⟩ ω}).toReal := by
      have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) M,
          2 * t * tail t = (ENNReal.ofReal (2 * t) * P {ω | t < X ⟨0, hn⟩ ω}).toReal := by
        intro t ht
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [ht.1])]
        rfl
      rw [show m2 = ∫ t in Set.Ioc 0 M, (ENNReal.ofReal (2 * t) * P {ω | t < X ⟨0, hn⟩ ω}).toReal from
        setIntegral_congr_fun measurableSet_Ioc hcongr]
      exact integral_toReal hm_tail.aemeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ =>
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _))
    rw [hm2_eq', ← hl, ← hL, ENNReal.toReal_ofReal (integral_nonneg fun ω => sq_nonneg _)]
  refine ⟨hδ_eq, hm2_eq, fun hδ_lt => ?_⟩
  rw [hm2_eq, hδ_eq]
  rw [hδ_eq] at hδ_lt
  exact truncated_chebyshev_core P n hn X hmeas hInd hId hnn hInt
    M x hM hx (fun u => min u M) (measurable_id.min measurable_const)
    (fun u hu => min_eq_left hu) (fun u hu => ⟨le_min hu (le_of_lt hM), min_le_right _ _⟩) hδ_lt

private lemma part3b_ind {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P)
    (hId : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ X ⟨0, hn⟩ ω)
    (hInt : Integrable (X ⟨0, hn⟩) P)
    (M x : ℝ) (hM : 0 < M) (hx : 0 < x) :
    let μ := ∫ ω, X ⟨0, hn⟩ ω ∂P
    let tail := tailProb P (X ⟨0, hn⟩)
    let δ := ∫ ω in {ω | M < X ⟨0, hn⟩ ω}, X ⟨0, hn⟩ ω ∂P
    let m2 := ∫ t in Set.Ioc 0 M, 2 * t * (tail t - tail M)
    m2 = ∫ ω in {ω | X ⟨0, hn⟩ ω ≤ M}, (X ⟨0, hn⟩ ω) ^ 2 ∂P ∧
    (δ < x →
      P {ω | x ≤ |(∑ i, X i ω) / n - μ|} ≤
        ENNReal.ofReal ((n : ℝ) * tail M + m2 / ((n : ℝ) * (x - δ) ^ 2))) := by
  intro μ tail δ m2
  let g : ℝ → ℝ := fun u => if u ≤ M then u else 0
  have hg : Measurable g := Measurable.ite measurableSet_Iic measurable_id measurable_const
  have hg_comp : (fun ω => g (X ⟨0, hn⟩ ω)) =
      ({ω | X ⟨0, hn⟩ ω ≤ M}).indicator (X ⟨0, hn⟩) := by
    ext ω; by_cases h : X ⟨0, hn⟩ ω ≤ M <;> simp [g, h]
  have hsq_comp : (fun ω => (g (X ⟨0, hn⟩ ω)) ^ 2) =
      ({ω | X ⟨0, hn⟩ ω ≤ M}).indicator (fun ω => (X ⟨0, hn⟩ ω) ^ 2) := by
    ext ω; by_cases h : X ⟨0, hn⟩ ω ≤ M <;> simp [g, h]
  have hset_le : MeasurableSet {ω | X ⟨0, hn⟩ ω ≤ M} := measurableSet_Iic.preimage (hmeas ⟨0, hn⟩)
  have hset_gt : MeasurableSet {ω | M < X ⟨0, hn⟩ ω} := measurableSet_Ioi.preimage (hmeas ⟨0, hn⟩)
  have hδ_eq : δ = μ - ∫ ω, g (X ⟨0, hn⟩ ω) ∂P := by
    have hsplit := integral_add_compl hset_le hInt
    have hcompl : {ω | X ⟨0, hn⟩ ω ≤ M}ᶜ = {ω | M < X ⟨0, hn⟩ ω} := by
      ext ω; simp [not_le]
    rw [hcompl] at hsplit
    rw [hg_comp, integral_indicator hset_le]
    linarith
  have hsq_eq_ind : ∫ ω, (g (X ⟨0, hn⟩ ω)) ^ 2 ∂P =
      ∫ ω in {ω | X ⟨0, hn⟩ ω ≤ M}, (X ⟨0, hn⟩ ω) ^ 2 ∂P := by
    rw [hsq_comp, integral_indicator hset_le]
  have hm2_eq : m2 = ∫ ω in {ω | X ⟨0, hn⟩ ω ≤ M}, (X ⟨0, hn⟩ ω) ^ 2 ∂P := by
    have hsq_int : Integrable (fun ω => (g (X ⟨0, hn⟩ ω)) ^ 2) P :=
      Integrable.of_bound ((hg.comp (hmeas ⟨0, hn⟩)).pow_const 2).aestronglyMeasurable (M ^ 2)
        (hnn.mono fun ω hω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          by_cases h : X ⟨0, hn⟩ ω ≤ M
          · simp only [g, h, ↓reduceIte]; exact sq_le_sq' (by linarith) h
          · simp [g, h, sq_nonneg])
    have hl := lintegral_ind_sq_eq_tail P (X ⟨0, hn⟩) (hmeas ⟨0, hn⟩) hnn M hM
    have hL : ENNReal.ofReal (∫ ω in {ω | X ⟨0, hn⟩ ω ≤ M}, (X ⟨0, hn⟩ ω) ^ 2 ∂P) =
        ∫⁻ ω in {ω | X ⟨0, hn⟩ ω ≤ M}, ENNReal.ofReal ((X ⟨0, hn⟩ ω) ^ 2) ∂P := by
      have hi_on : IntegrableOn (fun ω => (X ⟨0, hn⟩ ω) ^ 2) {ω | X ⟨0, hn⟩ ω ≤ M} P :=
        hsq_int.integrableOn.congr_fun (fun ω hω => by
          have : X ⟨0, hn⟩ ω ≤ M := hω
          simp [g, this]) hset_le
      exact ofReal_integral_eq_lintegral_ofReal hi_on (ae_of_all _ fun ω => sq_nonneg _)
    have hm_diff : Measurable (fun t : ℝ =>
        ENNReal.ofReal (2 * t) * P {ω | t < X ⟨0, hn⟩ ω ∧ X ⟨0, hn⟩ ω ≤ M}) := by
      have hanti : Antitone (fun t : ℝ => P {ω | t < X ⟨0, hn⟩ ω ∧ X ⟨0, hn⟩ ω ≤ M}) :=
        fun a b hab => measure_mono fun ω hω => ⟨lt_of_le_of_lt hab hω.1, hω.2⟩
      exact (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)).mul hanti.measurable
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) M,
        2 * t * (tail t - tail M) =
          (ENNReal.ofReal (2 * t) * P {ω | t < X ⟨0, hn⟩ ω ∧ X ⟨0, hn⟩ ω ≤ M}).toReal := by
      intro t ht
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [ht.1])]
      congr 1
      have hdisj : {ω | t < X ⟨0, hn⟩ ω} =
          {ω | t < X ⟨0, hn⟩ ω ∧ X ⟨0, hn⟩ ω ≤ M} ∪ {ω | M < X ⟨0, hn⟩ ω} := by
        ext ω; constructor
        · intro hω
          by_cases hMω : X ⟨0, hn⟩ ω ≤ M
          · exact Or.inl ⟨hω, hMω⟩
          · exact Or.inr (lt_of_not_ge hMω)
        · rintro (⟨hω, _⟩ | hω)
          · exact hω
          · exact lt_of_le_of_lt ht.2 hω
      have hd : Disjoint {ω | t < X ⟨0, hn⟩ ω ∧ X ⟨0, hn⟩ ω ≤ M} {ω | M < X ⟨0, hn⟩ ω} :=
        Set.disjoint_left.mpr fun ω h1 h2 => not_lt_of_ge h1.2 h2
      have hadd : P {ω | t < X ⟨0, hn⟩ ω} =
          P {ω | t < X ⟨0, hn⟩ ω ∧ X ⟨0, hn⟩ ω ≤ M} + P {ω | M < X ⟨0, hn⟩ ω} := by
        rw [hdisj, measure_union hd hset_gt]
      have htr := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at htr
      dsimp only [tail, tailProb]; linarith
    have hm2_eq' : m2 = (∫⁻ t in Set.Ioc 0 M,
        ENNReal.ofReal (2 * t) * P {ω | t < X ⟨0, hn⟩ ω ∧ X ⟨0, hn⟩ ω ≤ M}).toReal := by
      rw [show m2 = ∫ t in Set.Ioc 0 M,
          (ENNReal.ofReal (2 * t) * P {ω | t < X ⟨0, hn⟩ ω ∧ X ⟨0, hn⟩ ω ≤ M}).toReal from
        setIntegral_congr_fun measurableSet_Ioc hcongr]
      exact integral_toReal hm_diff.aemeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ =>
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _))
    rw [hm2_eq', ← hl, ← hL, ENNReal.toReal_ofReal (setIntegral_nonneg hset_le fun ω _ => sq_nonneg _)]
  refine ⟨hm2_eq, fun hδ_lt => ?_⟩
  rw [hm2_eq, ← hsq_eq_ind, hδ_eq]
  rw [hδ_eq] at hδ_lt
  exact truncated_chebyshev_core P n hn X hmeas hInd hId hnn hInt M x hM hx g hg
    (fun u hu => if_pos hu) (fun u hu => by
      by_cases h : u ≤ M
      · simp [g, h, hu]
      · simp [g, h, le_of_lt hM]) hδ_lt

/-! ### Part 4: Ottaviani, Lévy, and Hoffmann-Jørgensen inequalities -/

private def firstExit {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (t : ℝ) (k : ℕ) : Set Ω :=
  {ω | (∀ j < k, |partSum X j ω| ≤ t) ∧ t < |partSum X k ω|}

private lemma measurable_partSum {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (partSum X k) :=
  Finset.measurable_sum Finset.univ fun j _ => by
    by_cases h : j.val < k
    · simp only [h, ↓reduceIte]; exact hmeas j
    · simp only [h, ↓reduceIte]; exact measurable_const

private lemma measurableSet_firstExit {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (t : ℝ) (k : ℕ) :
    MeasurableSet (firstExit X t k) := by
  have h1 : MeasurableSet {ω | ∀ j < k, |partSum X j ω| ≤ t} := by
    have : {ω | ∀ j < k, |partSum X j ω| ≤ t} = ⋂ j ∈ Finset.range k, {ω | |partSum X j ω| ≤ t} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ =>
      measurableSet_le (measurable_partSum X hmeas j).abs measurable_const
  have h2 : MeasurableSet {ω | t < |partSum X k ω|} :=
    measurableSet_lt measurable_const (measurable_partSum X hmeas k).abs
  exact h1.inter h2

private lemma firstExit_disjoint {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (t : ℝ) :
    Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) (firstExit X t) := by
  intro k _ l _ hkl
  refine Set.disjoint_left.mpr fun ω hk hl => ?_
  rcases lt_or_gt_of_ne hkl with h | h
  · exact not_lt_of_ge (hl.1 k h) hk.2
  · exact not_lt_of_ge (hk.1 l h) hl.2

private lemma firstExit_biUnion {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (⋃ k ∈ Finset.Icc 1 n, firstExit X t k) = {ω | ∃ k ≤ n, t < |partSum X k ω|} := by
  ext ω; constructor
  · intro hω
    simp only [Set.mem_iUnion, Finset.mem_Icc] at hω
    obtain ⟨k, ⟨_, hkn⟩, _, hgt⟩ := hω
    exact ⟨k, hkn, hgt⟩
  · intro ⟨k, hkn, hgt⟩
    have hex : ∃ m : ℕ, m ≤ n ∧ t < |partSum X m ω| := ⟨k, hkn, hgt⟩
    let m0 := Nat.find hex
    have hm0 := Nat.find_spec hex
    have hm0_pos : 1 ≤ m0 := by
      by_contra h0
      have : m0 = 0 := by omega
      have hp0 : partSum X 0 ω = 0 := by simp [partSum]
      change m0 ≤ n ∧ t < |partSum X m0 ω| at hm0
      rw [this, hp0, abs_zero] at hm0
      exact not_lt_of_ge ht hm0.2
    simp only [Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨m0, ⟨hm0_pos, hm0.1⟩, fun j hj => ?_, hm0.2⟩
    have := Nat.find_min hex hj
    push Not at this
    exact this (le_trans (le_of_lt hj) hm0.1)

private lemma indepSet_prefix_suffix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (X : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (k : ℕ) {A B : Set Ω}
    (hA : MeasurableSet[⨆ i ∈ ({j : Fin n | j.val < k} : Set (Fin n)),
      MeasurableSpace.comap (X i) inferInstance] A)
    (hB : MeasurableSet[⨆ i ∈ ({j : Fin n | k ≤ j.val} : Set (Fin n)),
      MeasurableSpace.comap (X i) inferInstance] B) :
    P (A ∩ B) = P A * P B := by
  let S : Set (Fin n) := {j | j.val < k}
  let T : Set (Fin n) := {j | k ≤ j.val}
  have hdisj : Disjoint S T := Set.disjoint_left.mpr fun j h1 h2 => by
    change j.val < k at h1; change k ≤ j.val at h2; exact not_lt_of_ge h2 h1
  have hle : ∀ i : Fin n, MeasurableSpace.comap (X i) inferInstance ≤ ‹MeasurableSpace Ω› :=
    fun i => (hmeas i).comap_le
  have hi : Indep (⨆ i ∈ S, MeasurableSpace.comap (X i) inferInstance)
      (⨆ i ∈ T, MeasurableSpace.comap (X i) inferInstance) P :=
    indep_iSup_of_disjoint hle hInd hdisj
  exact (Indep_iff _ _ _).mp hi A B hA hB

private lemma measurable_partSum_prefix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Fin n → Ω → ℝ) (k j : ℕ) (hjk : j ≤ k) :
    @Measurable Ω ℝ (⨆ i ∈ ({i : Fin n | i.val < k} : Set (Fin n)),
      MeasurableSpace.comap (X i) inferInstance) _ (partSum X j) := by
  let mS : MeasurableSpace Ω := ⨆ i ∈ ({i : Fin n | i.val < k} : Set (Fin n)),
    MeasurableSpace.comap (X i) inferInstance
  have hterm : ∀ i : Fin n, @Measurable Ω ℝ mS _ (fun ω => if i.val < j then X i ω else 0) := by
    intro i
    by_cases hi : i.val < j
    · simp only [hi, ↓reduceIte]
      have hmem : i ∈ ({i : Fin n | i.val < k} : Set (Fin n)) := lt_of_lt_of_le hi hjk
      have hle : MeasurableSpace.comap (X i) inferInstance ≤ mS :=
        le_iSup₂_of_le i hmem le_rfl
      exact (comap_measurable (X i)).mono hle le_rfl
    · simp only [hi, ↓reduceIte]; exact @measurable_const ℝ Ω _ mS 0
  letI : MeasurableSpace Ω := mS
  exact Finset.measurable_sum Finset.univ fun i _ => hterm i

private lemma measurable_suffix_sum {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Fin n → Ω → ℝ) (k : ℕ) :
    @Measurable Ω ℝ (⨆ i ∈ ({i : Fin n | k ≤ i.val} : Set (Fin n)),
      MeasurableSpace.comap (X i) inferInstance) _ (fun ω => partSum X n ω - partSum X k ω) := by
  let mT : MeasurableSpace Ω := ⨆ i ∈ ({i : Fin n | k ≤ i.val} : Set (Fin n)),
    MeasurableSpace.comap (X i) inferInstance
  have heq : (fun ω => partSum X n ω - partSum X k ω) =
      fun ω => ∑ i : Fin n, if k ≤ i.val then X i ω else 0 := by
    ext ω; simp only [partSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < k
    · simp [hi, i.isLt, not_le_of_gt hi]
    · simp [hi, i.isLt, le_of_not_gt hi]
  rw [heq]
  have hterm : ∀ i : Fin n, @Measurable Ω ℝ mT _ (fun ω => if k ≤ i.val then X i ω else 0) := by
    intro i
    by_cases hi : k ≤ i.val
    · simp only [hi, ↓reduceIte]
      have hle : MeasurableSpace.comap (X i) inferInstance ≤ mT :=
        le_iSup₂_of_le i hi le_rfl
      exact (comap_measurable (X i)).mono hle le_rfl
    · simp only [hi, ↓reduceIte]; exact @measurable_const ℝ Ω _ mT 0
  letI : MeasurableSpace Ω := mT
  exact Finset.measurable_sum Finset.univ fun i _ => hterm i

private lemma measurableSet_firstExit_prefix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Fin n → Ω → ℝ) (t : ℝ) (k : ℕ) :
    MeasurableSet[⨆ i ∈ ({i : Fin n | i.val < k} : Set (Fin n)),
      MeasurableSpace.comap (X i) inferInstance] (firstExit X t k) := by
  let mS : MeasurableSpace Ω := ⨆ i ∈ ({i : Fin n | i.val < k} : Set (Fin n)),
    MeasurableSpace.comap (X i) inferInstance
  have h1 : MeasurableSet[mS] {ω | ∀ j < k, |partSum X j ω| ≤ t} := by
    have : {ω | ∀ j < k, |partSum X j ω| ≤ t} = ⋂ j ∈ Finset.range k, {ω | |partSum X j ω| ≤ t} := by
      ext ω; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    exact measurableSet_Iic.preimage (continuous_abs.measurable.comp
      (measurable_partSum_prefix X k j (le_of_lt (Finset.mem_range.mp hj))))
  have h2 : MeasurableSet[mS] {ω | t < |partSum X k ω|} :=
    measurableSet_Ioi.preimage (continuous_abs.measurable.comp (measurable_partSum_prefix X k k le_rfl))
  exact h1.inter h2

private lemma sign_flip_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hsymm : ∀ i, P.map (X i) = P.map (fun ω => -X i ω)) (p : Fin n → Bool) :
    P.map (fun ω (i : Fin n) => if p i then -X i ω else X i ω) =
      P.map (fun ω (i : Fin n) => X i ω) := by
  let ψ : Fin n → ℝ → ℝ := fun i r => if p i then -r else r
  have hψ : ∀ i, Measurable (ψ i) := fun i => by
    cases hp : p i
    · simp only [ψ, hp, Bool.false_eq_true, ↓reduceIte]; exact measurable_id
    · simp only [ψ, hp, ↓reduceIte]; exact measurable_neg
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun f i => ψ i (f i)
  have hφ : Measurable φ := measurable_pi_lambda _ fun i => (hψ i).comp (measurable_pi_apply i)
  have hX : Measurable (fun ω (i : Fin n) => X i ω) := measurable_pi_lambda _ hmeas
  have hcomp : (fun ω (i : Fin n) => if p i then -X i ω else X i ω) =
      φ ∘ (fun ω (i : Fin n) => X i ω) := rfl
  rw [hcomp, ← Measure.map_map hφ hX]
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)).mp hInd]
  have hpi : Measure.map φ (Measure.pi fun i => P.map (X i)) =
      Measure.pi fun i => (P.map (X i)).map (ψ i) :=
    Measure.pi_map_pi (μ := fun i => P.map (X i)) (f := ψ)
      (fun i => (hψ i).aemeasurable)
  rw [hpi]
  congr 1; funext i
  cases hp : p i
  · simp [ψ, hp]
  · simp only [ψ, hp, ↓reduceIte]
    rw [Measure.map_map measurable_neg (hmeas i)]
    exact (hsymm i).symm

private lemma part4a_ottaviani {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (t s : ℝ) (c : ℝ≥0∞) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hc : ∀ k ≤ n, P {ω | s < |partSum X n ω - partSum X k ω|} ≤ c) :
    (1 - c) * P {ω | ∃ k ≤ n, t + s < |partSum X k ω|} ≤ P {ω | t < |partSum X n ω|} := by
  have hU := firstExit_biUnion X (add_nonneg ht hs)
  rw [← hU, measure_biUnion_finset (firstExit_disjoint X (t + s))
    (fun k _ => measurableSet_firstExit X hmeas (t + s) k), Finset.mul_sum]
  have hstep : ∀ k ∈ Finset.Icc 1 n,
      (1 - c) * P (firstExit X (t + s) k) ≤
        P (firstExit X (t + s) k ∩ {ω | |partSum X n ω - partSum X k ω| ≤ s}) := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hB_meas : MeasurableSet[⨆ i ∈ ({i : Fin n | k ≤ i.val} : Set (Fin n)),
        MeasurableSpace.comap (X i) inferInstance]
        {ω | |partSum X n ω - partSum X k ω| ≤ s} :=
      measurableSet_Iic.preimage (continuous_abs.measurable.comp (measurable_suffix_sum X k))
    rw [indepSet_prefix_suffix P X hmeas hInd k (measurableSet_firstExit_prefix X (t + s) k) hB_meas,
        mul_comm]
    refine mul_le_mul_right ?_ _
    have hcomp : {ω | |partSum X n ω - partSum X k ω| ≤ s}ᶜ =
        {ω | s < |partSum X n ω - partSum X k ω|} := by ext ω; simp [not_le]
    have hms : MeasurableSet {ω | |partSum X n ω - partSum X k ω| ≤ s} :=
      measurableSet_le ((measurable_partSum X hmeas n).sub (measurable_partSum X hmeas k)).abs
        measurable_const
    have hadd : P {ω | |partSum X n ω - partSum X k ω| ≤ s} +
        P {ω | s < |partSum X n ω - partSum X k ω|} = 1 := by
      rw [← hcomp, measure_add_measure_compl hms, measure_univ]
    exact tsub_le_iff_right.mpr (by rw [← hadd]; exact add_le_add_right (hc k hkn) _)
  have hsub : (⋃ k ∈ Finset.Icc 1 n,
      firstExit X (t + s) k ∩ {ω | |partSum X n ω - partSum X k ω| ≤ s}) ⊆
      {ω | t < |partSum X n ω|} := by
    intro ω hω
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_inter_iff] at hω
    obtain ⟨k, _, ⟨_, hgt⟩, hle⟩ := hω
    have htri : |partSum X k ω| ≤ |partSum X n ω| + |partSum X n ω - partSum X k ω| := by
      simpa [sub_sub_cancel] using abs_sub (partSum X n ω) (partSum X n ω - partSum X k ω)
    simp only [Set.mem_setOf_eq] at hgt hle ⊢; linarith
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ)
      (fun k => firstExit X (t + s) k ∩ {ω | |partSum X n ω - partSum X k ω| ≤ s}) :=
    fun k hk l hl hkl => ((firstExit_disjoint X (t + s) hk hl hkl).mono
      Set.inter_subset_left Set.inter_subset_left)
  calc ∑ k ∈ Finset.Icc 1 n, (1 - c) * P (firstExit X (t + s) k)
      ≤ ∑ k ∈ Finset.Icc 1 n,
          P (firstExit X (t + s) k ∩ {ω | |partSum X n ω - partSum X k ω| ≤ s}) :=
        Finset.sum_le_sum hstep
    _ = P (⋃ k ∈ Finset.Icc 1 n,
          firstExit X (t + s) k ∩ {ω | |partSum X n ω - partSum X k ω| ≤ s}) :=
        (measure_biUnion_finset hdisj (fun k _ =>
          (measurableSet_firstExit X hmeas (t + s) k).inter
            (measurableSet_le ((measurable_partSum X hmeas n).sub (measurable_partSum X hmeas k)).abs
              measurable_const))).symm
    _ ≤ P {ω | t < |partSum X n ω|} := measure_mono hsub

private lemma part4b_levy {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hsymm : ∀ i, P.map (X i) = P.map (fun ω => -X i ω))
    (t : ℝ) (ht : 0 ≤ t) :
    P {ω | ∃ k ≤ n, t < |partSum X k ω|} ≤ 2 * P {ω | t < |partSum X n ω|} := by
  have hU := firstExit_biUnion X ht
  rw [← hU, measure_biUnion_finset (firstExit_disjoint X t)
    (fun k _ => measurableSet_firstExit X hmeas t k)]
  have hstep : ∀ k ∈ Finset.Icc 1 n,
      P (firstExit X t k) ≤ 2 * P (firstExit X t k ∩ {ω | t < |partSum X n ω|}) := by
    intro k _
    let f : Ω → (Fin n → ℝ) := fun ω i => X i ω
    let g : Ω → (Fin n → ℝ) := fun ω i => if decide (k ≤ i.val) then -X i ω else X i ω
    have hf : Measurable f := measurable_pi_lambda _ hmeas
    have hlaw : P.map g = P.map f :=
      sign_flip_law P X hmeas hInd hsymm (fun i => decide (k ≤ i.val))
    let ps : (Fin n → ℝ) → ℕ → ℝ := fun v m => ∑ j : Fin n, if j.val < m then v j else 0
    have hps_m : ∀ m, Measurable (fun v => ps v m) := fun m =>
      Finset.measurable_sum Finset.univ fun j _ => by
        by_cases h : j.val < m
        · simp only [h, ↓reduceIte]; exact measurable_pi_apply j
        · simp only [h, ↓reduceIte]; exact measurable_const
    let Epos : Set (Fin n → ℝ) := {v | (∀ j < k, |ps v j| ≤ t) ∧ t < ps v k ∧ 0 ≤ ps v n - ps v k}
    let Eneg : Set (Fin n → ℝ) := {v | (∀ j < k, |ps v j| ≤ t) ∧ t < ps v k ∧ ps v n - ps v k ≤ 0}
    let Fpos : Set (Fin n → ℝ) := {v | (∀ j < k, |ps v j| ≤ t) ∧ ps v k < -t ∧ ps v n - ps v k ≤ 0}
    let Fneg : Set (Fin n → ℝ) := {v | (∀ j < k, |ps v j| ≤ t) ∧ ps v k < -t ∧ 0 ≤ ps v n - ps v k}
    have hps_pref : ∀ ω m, m ≤ k → ps (g ω) m = ps (f ω) m := by
      intro ω m hm; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjm : j.val < m
      · have : ¬ k ≤ j.val := by omega
        simp [g, f, hjm, this]
      · simp [hjm]
    have hps_suff : ∀ ω, ps (g ω) n - ps (g ω) k = -(ps (f ω) n - ps (f ω) k) := by
      intro ω
      simp only [ps, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjk : j.val < k
      · simp [g, f, hjk, j.isLt]
      · have : k ≤ j.val := le_of_not_gt hjk
        simp [g, f, hjk, j.isLt, this]
    have hm_set : ∀ (P1 : (Fin n → ℝ) → Prop), MeasurableSet {v | P1 v} →
        MeasurableSet {v | (∀ j < k, |ps v j| ≤ t) ∧ P1 v} := by
      intro P1 hP1
      have h1 : MeasurableSet {v | ∀ j < k, |ps v j| ≤ t} := by
        have : {v | ∀ j < k, |ps v j| ≤ t} = ⋂ j ∈ Finset.range k, {v | |ps v j| ≤ t} := by
          ext v; simp
        rw [this]; exact Finset.measurableSet_biInter _ fun j _ =>
          measurableSet_le (hps_m j).abs measurable_const
      exact h1.inter hP1
    have hEpos_m : MeasurableSet Epos := hm_set _
      ((measurableSet_lt measurable_const (hps_m k)).inter
        (measurableSet_le measurable_const ((hps_m n).sub (hps_m k))))
    have hEneg_m : MeasurableSet Eneg := hm_set _
      ((measurableSet_lt measurable_const (hps_m k)).inter
        (measurableSet_le ((hps_m n).sub (hps_m k)) measurable_const))
    have hFpos_m : MeasurableSet Fpos := hm_set _
      ((measurableSet_lt (hps_m k) measurable_const).inter
        (measurableSet_le ((hps_m n).sub (hps_m k)) measurable_const))
    have hFneg_m : MeasurableSet Fneg := hm_set _
      ((measurableSet_lt (hps_m k) measurable_const).inter
        (measurableSet_le measurable_const ((hps_m n).sub (hps_m k))))
    have hsym_E : P (f ⁻¹' Eneg) = P (f ⁻¹' Epos) := by
      have hpre : g ⁻¹' Epos = f ⁻¹' Eneg := by
        ext ω
        simp only [Set.mem_preimage, Epos, Eneg, Set.mem_setOf_eq]
        constructor
        · intro ⟨h1, h2, h3⟩
          refine ⟨fun j hj => by have := h1 j hj; rwa [hps_pref ω j (le_of_lt hj)] at this,
            by rwa [hps_pref ω k le_rfl] at h2, ?_⟩
          rw [hps_suff] at h3; linarith
        · intro ⟨h1, h2, h3⟩
          refine ⟨fun j hj => by rw [hps_pref ω j (le_of_lt hj)]; exact h1 j hj,
            by rw [hps_pref ω k le_rfl]; exact h2, ?_⟩
          rw [hps_suff]; linarith
      have hg_m : Measurable g := measurable_pi_lambda _ fun i => by
        by_cases hi : k ≤ i.val
        · simp only [g, hi, decide_true, ↓reduceIte]; exact (hmeas i).neg
        · simp only [g, hi, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hmeas i
      calc P (f ⁻¹' Eneg) = P (g ⁻¹' Epos) := by rw [hpre]
        _ = (P.map g) Epos := (Measure.map_apply hg_m hEpos_m).symm
        _ = (P.map f) Epos := by rw [hlaw]
        _ = P (f ⁻¹' Epos) := Measure.map_apply hf hEpos_m
    have hsym_F : P (f ⁻¹' Fneg) = P (f ⁻¹' Fpos) := by
      have hpre : g ⁻¹' Fpos = f ⁻¹' Fneg := by
        ext ω
        simp only [Set.mem_preimage, Fpos, Fneg, Set.mem_setOf_eq]
        constructor
        · intro ⟨h1, h2, h3⟩
          refine ⟨fun j hj => by have := h1 j hj; rwa [hps_pref ω j (le_of_lt hj)] at this,
            by rwa [hps_pref ω k le_rfl] at h2, ?_⟩
          rw [hps_suff] at h3; linarith
        · intro ⟨h1, h2, h3⟩
          refine ⟨fun j hj => by rw [hps_pref ω j (le_of_lt hj)]; exact h1 j hj,
            by rw [hps_pref ω k le_rfl]; exact h2, ?_⟩
          rw [hps_suff]; linarith
      have hg_m : Measurable g := measurable_pi_lambda _ fun i => by
        by_cases hi : k ≤ i.val
        · simp only [g, hi, ↓reduceIte]; exact (hmeas i).neg
        · simp only [g, hi, ↓reduceIte]; exact hmeas i
      calc P (f ⁻¹' Fneg) = P (g ⁻¹' Fpos) := by rw [hpre]
        _ = (P.map g) Fpos := (Measure.map_apply hg_m hFpos_m).symm
        _ = (P.map f) Fpos := by rw [hlaw]
        _ = P (f ⁻¹' Fpos) := Measure.map_apply hf hFpos_m
    have hcov : firstExit X t k ⊆ (f ⁻¹' Epos ∪ f ⁻¹' Eneg) ∪ (f ⁻¹' Fpos ∪ f ⁻¹' Fneg) := by
      intro ω ⟨h1, h2⟩
      have hpos_or_neg : t < partSum X k ω ∨ partSum X k ω < -t := by
        rcases lt_abs.mp h2 with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      have hsn := le_total 0 (partSum X n ω - partSum X k ω)
      rcases hpos_or_neg with hp | hn' <;> rcases hsn with hs | hs
      · exact Or.inl (Or.inl ⟨h1, hp, hs⟩)
      · exact Or.inl (Or.inr ⟨h1, hp, hs⟩)
      · exact Or.inr (Or.inr ⟨h1, hn', hs⟩)
      · exact Or.inr (Or.inl ⟨h1, hn', hs⟩)
    have hsub_E : f ⁻¹' Epos ⊆ firstExit X t k ∩ {ω | t < |partSum X n ω|} := by
      intro ω ⟨h1, h2, h3⟩
      change t < partSum X k ω at h2
      change 0 ≤ partSum X n ω - partSum X k ω at h3
      refine ⟨⟨h1, lt_of_lt_of_le h2 (le_abs_self _)⟩, ?_⟩
      exact lt_of_lt_of_le (by linarith : t < partSum X n ω) (le_abs_self _)
    have hsub_F : f ⁻¹' Fpos ⊆ firstExit X t k ∩ {ω | t < |partSum X n ω|} := by
      intro ω ⟨h1, h2, h3⟩
      change partSum X k ω < -t at h2
      change partSum X n ω - partSum X k ω ≤ 0 at h3
      refine ⟨⟨h1, lt_of_lt_of_le (by linarith : t < -partSum X k ω) (neg_le_abs _)⟩, ?_⟩
      exact lt_of_lt_of_le (by linarith : t < -partSum X n ω) (neg_le_abs _)
    have hdisj_EF : Disjoint (f ⁻¹' Epos) (f ⁻¹' Fpos) :=
      Set.disjoint_left.mpr fun ω h1 h2 => by linarith [h1.2.1, h2.2.1]
    calc P (firstExit X t k)
        ≤ P ((f ⁻¹' Epos ∪ f ⁻¹' Eneg) ∪ (f ⁻¹' Fpos ∪ f ⁻¹' Fneg)) := measure_mono hcov
      _ ≤ (P (f ⁻¹' Epos) + P (f ⁻¹' Eneg)) + (P (f ⁻¹' Fpos) + P (f ⁻¹' Fneg)) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
      _ = 2 * (P (f ⁻¹' Epos) + P (f ⁻¹' Fpos)) := by rw [hsym_E, hsym_F]; ring
      _ = 2 * P (f ⁻¹' Epos ∪ f ⁻¹' Fpos) := by
          rw [measure_union hdisj_EF (hFpos_m.preimage hf)]
      _ ≤ 2 * P (firstExit X t k ∩ {ω | t < |partSum X n ω|}) :=
          mul_le_mul_right (measure_mono (Set.union_subset hsub_E hsub_F)) _
  have hdisj_int : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ)
      (fun k => firstExit X t k ∩ {ω | t < |partSum X n ω|}) :=
    fun k hk l hl hkl => (firstExit_disjoint X t hk hl hkl).mono
      Set.inter_subset_left Set.inter_subset_left
  calc ∑ k ∈ Finset.Icc 1 n, P (firstExit X t k)
      ≤ ∑ k ∈ Finset.Icc 1 n, 2 * P (firstExit X t k ∩ {ω | t < |partSum X n ω|}) :=
        Finset.sum_le_sum hstep
    _ = 2 * ∑ k ∈ Finset.Icc 1 n, P (firstExit X t k ∩ {ω | t < |partSum X n ω|}) := by
        rw [Finset.mul_sum]
    _ = 2 * P (⋃ k ∈ Finset.Icc 1 n, firstExit X t k ∩ {ω | t < |partSum X n ω|}) := by
        rw [measure_biUnion_finset hdisj_int (fun k _ =>
          (measurableSet_firstExit X hmeas t k).inter
            (measurableSet_lt measurable_const (measurable_partSum X hmeas n).abs))]
    _ ≤ 2 * P {ω | t < |partSum X n ω|} :=
        mul_le_mul_right (measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)) _

private lemma tail_le_two_total {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hsymm : ∀ i, P.map (X i) = P.map (fun ω => -X i ω))
    (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t < |partSum X n ω - partSum X k ω|} ≤ 2 * P {ω | t < |partSum X n ω|} := by
  let f : Ω → (Fin n → ℝ) := fun ω i => X i ω
  let g : Ω → (Fin n → ℝ) := fun ω i => if decide (i.val < k) then -X i ω else X i ω
  have hf : Measurable f := measurable_pi_lambda _ hmeas
  have hg : Measurable g := measurable_pi_lambda _ fun i => by
    by_cases hi : i.val < k
    · simp only [g, hi, decide_true, ↓reduceIte]; exact (hmeas i).neg
    · simp only [g, hi, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hmeas i
  have hlaw : P.map g = P.map f :=
    sign_flip_law P X hmeas hInd hsymm (fun i => decide (i.val < k))
  let ps : (Fin n → ℝ) → ℕ → ℝ := fun v m => ∑ j : Fin n, if j.val < m then v j else 0
  have hps_m : ∀ m, Measurable (fun v => ps v m) := fun m =>
    Finset.measurable_sum Finset.univ fun j _ => by
      by_cases h : j.val < m
      · simp only [h, ↓reduceIte]; exact measurable_pi_apply j
      · simp only [h, ↓reduceIte]; exact measurable_const
  have hpref : ∀ ω, ps (g ω) k = -ps (f ω) k := by
    intro ω; simp only [ps, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < k <;> simp [g, f, hj]
  have hsuff : ∀ ω, ps (g ω) n - ps (g ω) k = ps (f ω) n - ps (f ω) k := by
    intro ω; simp only [ps, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < k <;> simp [g, f, hj, j.isLt]
  let Ep : Set (Fin n → ℝ) := {v | t < ps v n - ps v k ∧ 0 ≤ ps v k}
  let En : Set (Fin n → ℝ) := {v | t < ps v n - ps v k ∧ ps v k ≤ 0}
  let Fp : Set (Fin n → ℝ) := {v | ps v n - ps v k < -t ∧ ps v k ≤ 0}
  let Fn : Set (Fin n → ℝ) := {v | ps v n - ps v k < -t ∧ 0 ≤ ps v k}
  have hEp_m : MeasurableSet Ep :=
    (measurableSet_lt measurable_const ((hps_m n).sub (hps_m k))).inter
      (measurableSet_le measurable_const (hps_m k))
  have hFp_m : MeasurableSet Fp :=
    (measurableSet_lt ((hps_m n).sub (hps_m k)) measurable_const).inter
      (measurableSet_le (hps_m k) measurable_const)
  have hsym_E : P (f ⁻¹' En) = P (f ⁻¹' Ep) := by
    have hpre : g ⁻¹' Ep = f ⁻¹' En := by
      ext ω; simp only [Set.mem_preimage, Ep, En, Set.mem_setOf_eq]
      have hs := hsuff ω; have hp := hpref ω
      constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
    rw [← hpre, ← Measure.map_apply hg hEp_m, hlaw, Measure.map_apply hf hEp_m]
  have hsym_F : P (f ⁻¹' Fn) = P (f ⁻¹' Fp) := by
    have hpre : g ⁻¹' Fp = f ⁻¹' Fn := by
      ext ω; simp only [Set.mem_preimage, Fp, Fn, Set.mem_setOf_eq]
      have hs := hsuff ω; have hp := hpref ω
      constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
    rw [← hpre, ← Measure.map_apply hg hFp_m, hlaw, Measure.map_apply hf hFp_m]
  have hcov : {ω | t < |partSum X n ω - partSum X k ω|} ⊆
      (f ⁻¹' Ep ∪ f ⁻¹' En) ∪ (f ⁻¹' Fp ∪ f ⁻¹' Fn) := by
    intro ω hω
    change t < |partSum X n ω - partSum X k ω| at hω
    have h1 : t < partSum X n ω - partSum X k ω ∨ partSum X n ω - partSum X k ω < -t := by
      rcases lt_abs.mp hω with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases h1 with h1 | h1 <;> rcases le_total 0 (partSum X k ω) with h2 | h2
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  have hsub_E : f ⁻¹' Ep ⊆ {ω | t < |partSum X n ω|} := by
    intro ω ⟨h1, h2⟩
    change t < partSum X n ω - partSum X k ω at h1
    change 0 ≤ partSum X k ω at h2
    exact lt_of_lt_of_le (by linarith : t < partSum X n ω) (le_abs_self _)
  have hsub_F : f ⁻¹' Fp ⊆ {ω | t < |partSum X n ω|} := by
    intro ω ⟨h1, h2⟩
    change partSum X n ω - partSum X k ω < -t at h1
    change partSum X k ω ≤ 0 at h2
    exact lt_of_lt_of_le (by linarith : t < -partSum X n ω) (neg_le_abs _)
  have hdisj : Disjoint (f ⁻¹' Ep) (f ⁻¹' Fp) :=
    Set.disjoint_left.mpr fun ω h1 h2 => by linarith [h1.1, h2.1]
  calc P {ω | t < |partSum X n ω - partSum X k ω|}
      ≤ P ((f ⁻¹' Ep ∪ f ⁻¹' En) ∪ (f ⁻¹' Fp ∪ f ⁻¹' Fn)) := measure_mono hcov
    _ ≤ (P (f ⁻¹' Ep) + P (f ⁻¹' En)) + (P (f ⁻¹' Fp) + P (f ⁻¹' Fn)) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ = 2 * (P (f ⁻¹' Ep) + P (f ⁻¹' Fp)) := by rw [hsym_E, hsym_F]; ring
    _ = 2 * P (f ⁻¹' Ep ∪ f ⁻¹' Fp) := by rw [measure_union hdisj (hFp_m.preimage hf)]
    _ ≤ 2 * P {ω | t < |partSum X n ω|} :=
        mul_le_mul_right (measure_mono (Set.union_subset hsub_E hsub_F)) _

private lemma part4c_hj_general {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (t s : ℝ) (c : ℝ≥0∞) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hc : ∀ k ≤ n, P {ω | t < |partSum X n ω - partSum X k ω|} ≤ c) :
    P {ω | 2 * t + s < |partSum X n ω|} ≤
      P {ω | ∃ i : Fin n, s < |X i ω|} +
      P {ω | ∃ k ≤ n, t < |partSum X k ω|} * c := by
  have hsub : {ω | 2 * t + s < |partSum X n ω|} ⊆
      {ω | ∃ i : Fin n, s < |X i ω|} ∪
      (⋃ k ∈ Finset.Icc 1 n, firstExit X t k ∩ {ω | t < |partSum X n ω - partSum X k ω|}) := by
    intro ω hω
    by_cases hbig : ∃ i : Fin n, s < |X i ω|
    · exact Or.inl hbig
    · push Not at hbig
      refine Or.inr ?_
      have hex : ω ∈ {ω | ∃ k ≤ n, t < |partSum X k ω|} :=
        ⟨n, le_rfl, by change 2 * t + s < |partSum X n ω| at hω; linarith⟩
      rw [← firstExit_biUnion X ht] at hex
      simp only [Set.mem_iUnion, Finset.mem_Icc] at hex ⊢
      obtain ⟨k, ⟨hk1, hkn⟩, hprev, hgt⟩ := hex
      refine ⟨k, ⟨hk1, hkn⟩, ⟨hprev, hgt⟩, ?_⟩
      have hdiff : partSum X k ω - partSum X (k - 1) ω = X ⟨k - 1, by omega⟩ ω := by
        simp only [partSum, ← Finset.sum_sub_distrib]
        have : ∀ j : Fin n, (if j.val < k then X j ω else 0) -
            (if j.val < k - 1 then X j ω else 0) = if j.val = k - 1 then X j ω else 0 := by
          intro j
          by_cases h1 : j.val < k - 1
          · have h2 : j.val < k := by omega
            have h3 : j.val ≠ k - 1 := by omega
            simp [h1, h2, h3]
          · by_cases h2 : j.val = k - 1
            · have h3 : j.val < k := by omega
              rw [if_pos h3, if_neg h1, if_pos h2, sub_zero]
            · have h3 : ¬ j.val < k := by omega
              rw [if_neg h3, if_neg h1, if_neg h2, sub_zero]
        simp_rw [this]
        rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
        · simp
        · intro j _ hne; have : j.val ≠ k - 1 := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hSk_le : |partSum X k ω| ≤ t + s := by
        have h1 : |partSum X (k - 1) ω| ≤ t := hprev (k - 1) (by omega)
        have h2 : |X ⟨k - 1, by omega⟩ ω| ≤ s := hbig ⟨k - 1, by omega⟩
        have h3 : |partSum X k ω| ≤ |partSum X (k - 1) ω| + |X ⟨k - 1, by omega⟩ ω| := by
          have heq : partSum X (k - 1) ω + X ⟨k - 1, by omega⟩ ω = partSum X k ω := by linarith
          rw [← heq]; exact abs_add_le _ _
        linarith
      have htri : |partSum X n ω| ≤ |partSum X k ω| + |partSum X n ω - partSum X k ω| := by
        simpa [add_sub_cancel] using abs_add_le (partSum X k ω) (partSum X n ω - partSum X k ω)
      simp only [Set.mem_setOf_eq] at hω ⊢
      linarith
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ)
      (fun k => firstExit X t k ∩ {ω | t < |partSum X n ω - partSum X k ω|}) :=
    fun k hk l hl hkl => (firstExit_disjoint X t hk hl hkl).mono
      Set.inter_subset_left Set.inter_subset_left
  have hstep : ∀ k ∈ Finset.Icc 1 n,
      P (firstExit X t k ∩ {ω | t < |partSum X n ω - partSum X k ω|}) ≤
        P (firstExit X t k) * c := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hB_m : MeasurableSet[⨆ i ∈ ({i : Fin n | k ≤ i.val} : Set (Fin n)),
        MeasurableSpace.comap (X i) inferInstance]
        {ω | t < |partSum X n ω - partSum X k ω|} :=
      measurableSet_Ioi.preimage (continuous_abs.measurable.comp (measurable_suffix_sum X k))
    rw [indepSet_prefix_suffix P X hmeas hInd k (measurableSet_firstExit_prefix X t k) hB_m]
    exact mul_le_mul_right (hc k hkn) _
  calc P {ω | 2 * t + s < |partSum X n ω|}
      ≤ P {ω | ∃ i : Fin n, s < |X i ω|} +
        P (⋃ k ∈ Finset.Icc 1 n, firstExit X t k ∩ {ω | t < |partSum X n ω - partSum X k ω|}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = P {ω | ∃ i : Fin n, s < |X i ω|} +
        ∑ k ∈ Finset.Icc 1 n, P (firstExit X t k ∩ {ω | t < |partSum X n ω - partSum X k ω|}) := by
        rw [measure_biUnion_finset hdisj (fun k _ =>
          (measurableSet_firstExit X hmeas t k).inter
            (measurableSet_lt measurable_const
              ((measurable_partSum X hmeas n).sub (measurable_partSum X hmeas k)).abs))]
    _ ≤ P {ω | ∃ i : Fin n, s < |X i ω|} +
        ∑ k ∈ Finset.Icc 1 n, P (firstExit X t k) * c :=
        add_le_add_right (Finset.sum_le_sum hstep) _
    _ = P {ω | ∃ i : Fin n, s < |X i ω|} +
        (∑ k ∈ Finset.Icc 1 n, P (firstExit X t k)) * c := by rw [Finset.sum_mul]
    _ = P {ω | ∃ i : Fin n, s < |X i ω|} +
        P {ω | ∃ k ≤ n, t < |partSum X k ω|} * c := by
        rw [← measure_biUnion_finset (firstExit_disjoint X t)
          (fun k _ => measurableSet_firstExit X hmeas t k), firstExit_biUnion X ht]

private lemma part4d_hj_symm {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hsymm : ∀ i, P.map (X i) = P.map (fun ω => -X i ω))
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    P {ω | 2 * t + s < |partSum X n ω|} ≤
      P {ω | ∃ i : Fin n, s < |X i ω|} + 4 * (P {ω | t < |partSum X n ω|}) ^ 2 := by
  have h1 := part4c_hj_general P n X hmeas hInd t s (2 * P {ω | t < |partSum X n ω|}) ht hs
    (fun k _ => tail_le_two_total P n X hmeas hInd hsymm k t ht)
  have h2 := part4b_levy P n X hmeas hInd hsymm t ht
  refine h1.trans (add_le_add_right ?_ _)
  calc P {ω | ∃ k ≤ n, t < |partSum X k ω|} * (2 * P {ω | t < |partSum X n ω|})
      ≤ (2 * P {ω | t < |partSum X n ω|}) * (2 * P {ω | t < |partSum X n ω|}) :=
        mul_le_mul_left h2 _
    _ = 4 * (P {ω | t < |partSum X n ω|}) ^ 2 := by ring

/-! ### Part 5: Pareto(3/2) infinite-variance witness and explicit tail bound -/

private lemma lintegral_Ioi_rpow_eq {a p : ℝ} (ha : 0 < a) (hp : p < -1) :
    ∫⁻ x in Set.Ioi a, ENNReal.ofReal (x ^ p) = ENNReal.ofReal (-(a ^ (p + 1) / (p + 1))) := by
  have hint := integrableOn_Ioi_rpow_of_lt hp ha
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi a)] (fun x : ℝ => x ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Real.rpow_nonneg (le_of_lt (lt_trans ha hx)) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt hp ha, neg_div]

private lemma pareto_density_meas :
    Measurable (fun x : ℝ =>
      if 1 < x then ENNReal.ofReal ((3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) else 0) :=
  Measurable.ite measurableSet_Ioi
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _)))
    measurable_const

private lemma pareto_tail_aux (c : ℝ) (hc : 1 ≤ c) :
    OMA.S_mo_149397_c2.paretoMeasure {ω | c < ω} = ENNReal.ofReal (c ^ (-(3 / 2 : ℝ))) := by
  change OMA.S_mo_149397_c2.paretoMeasure (Set.Ioi c) = _
  rw [OMA.S_mo_149397_c2.paretoMeasure, withDensity_apply _ measurableSet_Ioi]
  have hcongr : ∀ x ∈ Set.Ioi c,
      (if 1 < x then ENNReal.ofReal ((3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) else 0) =
      ENNReal.ofReal (3 / 2) * ENNReal.ofReal (x ^ (-(5 / 2 : ℝ))) := by
    intro x hx
    have hx1 : 1 < x := lt_of_le_of_lt hc hx
    rw [if_pos hx1, ENNReal.ofReal_mul (by norm_num)]
  have hmr : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (-(5 / 2 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul _ hmr,
      lintegral_Ioi_rpow_eq (by linarith) (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; norm_num; ring

private lemma part5_pareto :
    IsProbabilityMeasure OMA.S_mo_149397_c2.paretoMeasure ∧
    (∀ x : ℝ, 1 ≤ x → OMA.S_mo_149397_c2.paretoMeasure {ω | x < ω} = ENNReal.ofReal (x ^ (-(3 / 2 : ℝ)))) ∧
    Integrable (fun ω : ℝ => ω) OMA.S_mo_149397_c2.paretoMeasure ∧
    (∫ ω : ℝ, ω ∂OMA.S_mo_149397_c2.paretoMeasure) = 3 ∧
    ¬ Integrable (fun ω : ℝ => ω ^ 2) OMA.S_mo_149397_c2.paretoMeasure ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, P.map (X i) = OMA.S_mo_149397_c2.paretoMeasure) →
      ∀ M x : ℝ, 1 ≤ M → 2 * M ^ (-(1 / 2 : ℝ)) < x →
        P {ω | x ≤ |(∑ i, X i ω) / n - 3|} ≤
          ENNReal.ofReal ((n : ℝ) * M ^ (-(3 / 2 : ℝ)) +
            (4 * M ^ (1 / 2 : ℝ) - 3) /
              ((n : ℝ) * (x - 2 * M ^ (-(1 / 2 : ℝ))) ^ 2)) := by
  have huniv : OMA.S_mo_149397_c2.paretoMeasure Set.univ = 1 := by
    have hsplit : (Set.univ : Set ℝ) = Set.Iic 1 ∪ Set.Ioi 1 := (Set.Iic_union_Ioi).symm
    have hd : Disjoint (Set.Iic (1 : ℝ)) (Set.Ioi 1) := Set.Iic_disjoint_Ioi le_rfl
    have h0 : OMA.S_mo_149397_c2.paretoMeasure (Set.Iic 1) = 0 := by
      rw [OMA.S_mo_149397_c2.paretoMeasure, withDensity_apply _ measurableSet_Iic]
      exact setLIntegral_eq_zero measurableSet_Iic fun x hx => by
        simp [not_lt_of_ge (Set.mem_Iic.mp hx)]
    rw [hsplit, measure_union hd measurableSet_Ioi, h0, zero_add]
    simpa [Set.Ioi] using pareto_tail_aux 1 le_rfl
  haveI hprob : IsProbabilityMeasure OMA.S_mo_149397_c2.paretoMeasure := ⟨huniv⟩
  have hlt1 : OMA.S_mo_149397_c2.paretoMeasure (Set.Iic 1) = 0 := by
    rw [OMA.S_mo_149397_c2.paretoMeasure, withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx => by
      simp [not_lt_of_ge (Set.mem_Iic.mp hx)]
  have hmean_lin : ∫⁻ ω : ℝ, ENNReal.ofReal ω ∂OMA.S_mo_149397_c2.paretoMeasure = ENNReal.ofReal 3 := by
    rw [OMA.S_mo_149397_c2.paretoMeasure, lintegral_withDensity_eq_lintegral_mul _ pareto_density_meas
          ENNReal.measurable_ofReal]
    let dens : ℝ → ℝ≥0∞ := fun x =>
      (if 1 < x then ENNReal.ofReal ((3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) else 0) * ENNReal.ofReal x
    have h0 : ∫⁻ ω in Set.Iic 1, dens ω = 0 :=
      setLIntegral_eq_zero measurableSet_Iic fun x hx => by
        simp [dens, not_lt_of_ge (Set.mem_Iic.mp hx)]
    have h1 : ∫⁻ ω in Set.Ioi 1, dens ω = ENNReal.ofReal 3 := by
      have hc : ∀ x ∈ Set.Ioi (1 : ℝ),
          dens x = ENNReal.ofReal (3 / 2) * ENNReal.ofReal (x ^ (-(3 / 2 : ℝ))) := by
        intro x hx
        have hx1 : 1 < x := Set.mem_Ioi.mp hx
        have hpos : 0 < x := by linarith
        dsimp only [dens]
        rw [if_pos hx1, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hpos) _)),
            ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [mul_assoc, ← Real.rpow_add_one (ne_of_gt hpos)]
        norm_num
      have hmr : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (-(3 / 2 : ℝ)))) :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
      rw [setLIntegral_congr_fun measurableSet_Ioi hc, lintegral_const_mul _ hmr,
          lintegral_Ioi_rpow_eq zero_lt_one (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; norm_num
    change ∫⁻ ω, dens ω ∂volume = ENNReal.ofReal 3
    rw [← setLIntegral_univ, ← Set.Iic_union_Ioi (a := (1 : ℝ)),
        lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl), h0, zero_add, h1]
  have hInt_p : Integrable (fun ω : ℝ => ω) OMA.S_mo_149397_c2.paretoMeasure := by
    have hnn : ∀ᵐ ω ∂OMA.S_mo_149397_c2.paretoMeasure, 0 ≤ ω := by
      have hsub : {ω : ℝ | ω < 0} ⊆ Set.Iic 1 :=
        fun x hx => le_of_lt (lt_trans (Set.mem_setOf_eq.mp hx) zero_lt_one)
      have hz : OMA.S_mo_149397_c2.paretoMeasure {ω : ℝ | ω < 0} = 0 := measure_mono_null hsub hlt1
      rw [ae_iff]
      have : {a : ℝ | ¬ 0 ≤ a} = {ω : ℝ | ω < 0} := by ext ω; simp [not_le]
      rw [this, hz]
    refine ⟨aestronglyMeasurable_id, ?_⟩
    have : ∫⁻ ω : ℝ, ‖ω‖ₑ ∂OMA.S_mo_149397_c2.paretoMeasure = ∫⁻ ω : ℝ, ENNReal.ofReal ω ∂OMA.S_mo_149397_c2.paretoMeasure := by
      refine lintegral_congr_ae (hnn.mono fun ω hω => ?_)
      rw [Real.enorm_eq_ofReal hω]
    rw [HasFiniteIntegral, this, hmean_lin]
    exact ENNReal.ofReal_lt_top
  have hmean_p : ∫ ω : ℝ, ω ∂OMA.S_mo_149397_c2.paretoMeasure = 3 := by
    have hnn : 0 ≤ᵐ[OMA.S_mo_149397_c2.paretoMeasure] (fun ω : ℝ => ω) := by
      have hsub : {ω : ℝ | ω < 0} ⊆ Set.Iic 1 :=
        fun x hx => le_of_lt (lt_trans (Set.mem_setOf_eq.mp hx) zero_lt_one)
      have hz : OMA.S_mo_149397_c2.paretoMeasure {ω : ℝ | ω < 0} = 0 := measure_mono_null hsub hlt1
      change ∀ᵐ ω ∂OMA.S_mo_149397_c2.paretoMeasure, 0 ≤ ω
      rw [ae_iff]
      have : {a : ℝ | ¬ 0 ≤ a} = {ω : ℝ | ω < 0} := by ext ω; simp [not_le]
      rw [this, hz]
    have := ofReal_integral_eq_lintegral_ofReal hInt_p hnn
    rw [hmean_lin] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (by norm_num)).mp this
  have hnot_sq : ¬ Integrable (fun ω : ℝ => ω ^ 2) OMA.S_mo_149397_c2.paretoMeasure := by
    intro hsq
    have hlin_lt : ∫⁻ ω : ℝ, ‖ω ^ 2‖ₑ ∂OMA.S_mo_149397_c2.paretoMeasure < ⊤ := hsq.hasFiniteIntegral
    have hsq_m : Measurable (fun ω : ℝ => ‖ω ^ 2‖ₑ) := (measurable_id.pow_const 2).enorm
    rw [OMA.S_mo_149397_c2.paretoMeasure,
        lintegral_withDensity_eq_lintegral_mul _ pareto_density_meas hsq_m] at hlin_lt
    have hle : ∫⁻ ω in Set.Ioi 1, ENNReal.ofReal (3 / 2) * ENNReal.ofReal (ω ^ (-(1 / 2 : ℝ))) ≤
        ∫⁻ ω : ℝ, (if 1 < ω then ENNReal.ofReal ((3 / 2 : ℝ) * ω ^ (-(5 / 2 : ℝ))) else 0) *
          ‖ω ^ 2‖ₑ ∂volume := by
      refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (Set.Ioi (1 : ℝ)) _)
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      have hpos : 0 < x := by linarith
      rw [if_pos hx1, Real.enorm_eq_ofReal (sq_nonneg x),
          ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hpos) _)),
          ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      rw [mul_assoc, ← Real.rpow_natCast x 2, ← Real.rpow_add hpos]
      norm_num
    have hfin_rpow : ∫⁻ ω in Set.Ioi 1, ENNReal.ofReal (ω ^ (-(1 / 2 : ℝ))) < ⊤ := by
      have hmr : Measurable (fun ω : ℝ => ENNReal.ofReal (ω ^ (-(1 / 2 : ℝ)))) :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
      have h1 : ENNReal.ofReal (3 / 2) * ∫⁻ ω in Set.Ioi 1, ENNReal.ofReal (ω ^ (-(1 / 2 : ℝ))) < ⊤ := by
        rw [← lintegral_const_mul _ hmr]
        exact lt_of_le_of_lt hle hlin_lt
      by_contra hinf
      push Not at hinf
      rw [top_le_iff.mp hinf, ENNReal.mul_top (by positivity)] at h1
      exact lt_irrefl ⊤ h1
    have hint_rpow : IntegrableOn (fun ω : ℝ => ω ^ (-(1 / 2 : ℝ))) (Set.Ioi 1) volume := by
      refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have : ∫⁻ ω in Set.Ioi (1 : ℝ), ‖ω ^ (-(1 / 2 : ℝ))‖ₑ ∂volume =
          ∫⁻ ω in Set.Ioi (1 : ℝ), ENNReal.ofReal (ω ^ (-(1 / 2 : ℝ))) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx =>
          Real.enorm_eq_ofReal (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _)
      rw [this]; exact hfin_rpow
    rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hint_rpow
    norm_num at hint_rpow
  refine ⟨hprob, pareto_tail_aux, hInt_p, hmean_p, hnot_sq, ?_⟩
  intro Ω _ P _ n hn X hmeas hInd hmap M x hM hx
  have hId : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P := fun i =>
    ⟨(hmeas i).aemeasurable, (hmeas ⟨0, hn⟩).aemeasurable, (hmap i).trans (hmap ⟨0, hn⟩).symm⟩
  have hnn : ∀ᵐ ω ∂P, 0 ≤ X ⟨0, hn⟩ ω := by
    have hz : P {ω | X ⟨0, hn⟩ ω < 0} = 0 := by
      change P ((X ⟨0, hn⟩) ⁻¹' Set.Iio 0) = 0
      rw [← Measure.map_apply (hmeas ⟨0, hn⟩) measurableSet_Iio, hmap ⟨0, hn⟩]
      exact measure_mono_null (show Set.Iio (0 : ℝ) ⊆ Set.Iic 1 from
        fun y hy => le_of_lt (lt_trans (Set.mem_Iio.mp hy) zero_lt_one)) hlt1
    rw [ae_iff]
    have : {a | ¬ 0 ≤ X ⟨0, hn⟩ a} = {ω | X ⟨0, hn⟩ ω < 0} := by ext ω; simp [not_le]
    rw [this, hz]
  have hInt_X : Integrable (X ⟨0, hn⟩) P := by
    have h1 : Integrable (fun ω : ℝ => ω) (P.map (X ⟨0, hn⟩)) := by rwa [hmap ⟨0, hn⟩]
    exact (integrable_map_measure (μ := P) (g := fun ω : ℝ => ω) (f := X ⟨0, hn⟩)
      aestronglyMeasurable_id (hmeas ⟨0, hn⟩).aemeasurable).mp h1
  have hμ_X : ∫ ω, X ⟨0, hn⟩ ω ∂P = 3 := by
    have := integral_map (μ := P) (φ := X ⟨0, hn⟩) (f := fun ω : ℝ => ω)
      (hmeas ⟨0, hn⟩).aemeasurable aestronglyMeasurable_id
    rw [hmap ⟨0, hn⟩, hmean_p] at this
    exact this.symm
  have htail_X : ∀ t : ℝ, tailProb P (X ⟨0, hn⟩) t =
      if 1 ≤ t then t ^ (-(3 / 2 : ℝ)) else 1 := by
    intro t
    have hm : P ((X ⟨0, hn⟩) ⁻¹' Set.Ioi t) = OMA.S_mo_149397_c2.paretoMeasure (Set.Ioi t) := by
      rw [← hmap ⟨0, hn⟩, Measure.map_apply (hmeas ⟨0, hn⟩) measurableSet_Ioi]
    simp only [tailProb, show {ω | t < X ⟨0, hn⟩ ω} = (X ⟨0, hn⟩) ⁻¹' Set.Ioi t from rfl, hm]
    by_cases ht1 : 1 ≤ t
    · have hp : OMA.S_mo_149397_c2.paretoMeasure (Set.Ioi t) = ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) :=
        pareto_tail_aux t ht1
      rw [if_pos ht1, hp, ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]
    · rw [if_neg ht1]
      have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi t := fun y hy => lt_trans (lt_of_not_ge ht1) hy
      have hp1 : OMA.S_mo_149397_c2.paretoMeasure (Set.Ioi 1) = 1 := by
        have := pareto_tail_aux 1 le_rfl
        simpa [Set.Ioi] using this
      have hge1 : 1 ≤ OMA.S_mo_149397_c2.paretoMeasure (Set.Ioi t) := by
        calc (1 : ℝ≥0∞) = OMA.S_mo_149397_c2.paretoMeasure (Set.Ioi 1) := hp1.symm
          _ ≤ OMA.S_mo_149397_c2.paretoMeasure (Set.Ioi t) := measure_mono hsub
      have hle1 : OMA.S_mo_149397_c2.paretoMeasure (Set.Ioi t) ≤ 1 := by
        calc OMA.S_mo_149397_c2.paretoMeasure (Set.Ioi t)
            ≤ OMA.S_mo_149397_c2.paretoMeasure Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := huniv
      rw [le_antisymm hle1 hge1, ENNReal.toReal_one]
  have hδ_val : ∫ t in Set.Ioi M, tailProb P (X ⟨0, hn⟩) t = 2 * M ^ (-(1 / 2 : ℝ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => by
          rw [htail_X t, if_pos (le_trans hM (le_of_lt ht))]]
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
    norm_num
    ring
  have hm2_val : ∫ t in Set.Ioc 0 M, 2 * t * tailProb P (X ⟨0, hn⟩) t =
      4 * M ^ (1 / 2 : ℝ) - 3 := by
    have hsplit : Set.Ioc (0 : ℝ) M = Set.Ioc 0 1 ∪ Set.Ioc 1 M := (Set.Ioc_union_Ioc_eq_Ioc zero_le_one hM).symm
    have hd : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioc 1 M) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hi1 : IntegrableOn (fun t : ℝ => 2 * t * tailProb P (X ⟨0, hn⟩) t) (Set.Ioc 0 1) volume := by
      refine IntegrableOn.congr_fun (f := fun t : ℝ => 2 * t)
        (continuous_const.mul continuous_id).integrableOn_Ioc ?_ measurableSet_Ioc
      intro t ht
      dsimp only
      by_cases ht1 : t = 1
      · subst ht1; rw [htail_X 1, if_pos le_rfl]; norm_num
      · have hlt : t < 1 := lt_of_le_of_ne ht.2 ht1
        rw [htail_X t, if_neg (not_le_of_gt hlt)]; ring
    have hi2 : IntegrableOn (fun t : ℝ => 2 * t * tailProb P (X ⟨0, hn⟩) t) (Set.Ioc 1 M) volume := by
      refine IntegrableOn.congr_fun (f := fun t : ℝ => 2 * t ^ (-(1 / 2 : ℝ)))
        ((ContinuousOn.rpow_const (continuousOn_id) (fun t ht => Or.inl (ne_of_gt (by
            have : (1 : ℝ) ≤ t := (Set.mem_Icc.mp ht).1; change (0 : ℝ) < t; linarith)))).const_mul 2
          |>.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self) ?_ measurableSet_Ioc
      intro t ht
      dsimp only
      have hpos : 0 < t := by linarith [ht.1]
      rw [htail_X t, if_pos (le_of_lt ht.1), mul_assoc]
      congr 1
      rw [← Real.rpow_one_add' (le_of_lt hpos) (by norm_num)]
      norm_num
    rw [hsplit, setIntegral_union hd measurableSet_Ioc hi1 hi2]
    have hv1 : ∫ t in Set.Ioc (0 : ℝ) 1, 2 * t * tailProb P (X ⟨0, hn⟩) t = 1 := by
      have : ∫ t in Set.Ioc (0 : ℝ) 1, 2 * t * tailProb P (X ⟨0, hn⟩) t =
          ∫ t in Set.Ioc (0 : ℝ) 1, 2 * t := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        by_cases ht1 : t = 1
        · subst ht1; rw [htail_X 1, if_pos le_rfl]; norm_num
        · have hlt : t < 1 := lt_of_le_of_ne ht.2 ht1
          rw [htail_X t, if_neg (not_le_of_gt hlt)]; ring
      rw [this, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
          integral_id]; norm_num
    have hv2 : ∫ t in Set.Ioc (1 : ℝ) M, 2 * t * tailProb P (X ⟨0, hn⟩) t = 4 * M ^ (1 / 2 : ℝ) - 4 := by
      have : ∫ t in Set.Ioc (1 : ℝ) M, 2 * t * tailProb P (X ⟨0, hn⟩) t =
          ∫ t in Set.Ioc (1 : ℝ) M, 2 * t ^ (-(1 / 2 : ℝ)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have hpos : 0 < t := by linarith [ht.1]
        rw [htail_X t, if_pos (le_of_lt ht.1), mul_assoc]
        congr 1
        rw [← Real.rpow_one_add' (le_of_lt hpos) (by norm_num)]
        norm_num
      rw [this, ← intervalIntegral.integral_of_le hM, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by norm_num, by
            intro h; rw [Set.mem_uIcc] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith⟩)]
      norm_num; ring
    rw [hv1, hv2]; ring
  have hM_pos : 0 < M := by linarith
  have hx_pos : 0 < x := lt_trans (mul_pos (by norm_num) (Real.rpow_pos_of_pos hM_pos _)) hx
  have hcap := (part3a_cap P n hn X hmeas hInd hId hnn hInt_X M x hM_pos hx_pos).2.2
  rw [hμ_X, hδ_val, hm2_val, htail_X M, if_pos hM] at hcap
  exact hcap hx

end OMA.P_mo_149397_c2

open OMA.S_mo_149397_c2 OMA.P_mo_149397_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_149397_c2.main :=
  ⟨part1_parent, part2_union_prod, part3a_cap, part3b_ind,
   part4a_ottaviani, part4b_levy, part4c_hj_general, part4d_hj_symm, part5_pareto⟩
