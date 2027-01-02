import OMAStatements.S_arxiv_2103_00913_c2
import Mathlib

namespace HeavyCLT
open MeasureTheory ProbabilityTheory Filter Set Topology OMA.S_arxiv_2103_00913_c2
open scoped ENNReal

noncomputable def rho (x : ℝ) : ℝ := (2 / 3 : ℝ) ^ (1 / 4 : ℝ) * (1 + |x|)

noncomputable def dens (x : ℝ) : ℝ := 3 / 2 / (1 + |x|) ^ 4

lemma rho_pow (x : ℝ) : rho x ^ (-4 : ℝ) = dens x := by
  have h1 : 0 < 1 + |x| := by positivity
  unfold rho dens
  rw [Real.mul_rpow (by positivity) h1.le, ← Real.rpow_mul (by norm_num), Real.rpow_neg h1.le]
  have : (1 + |x|) ^ (4 : ℝ) = (1 + |x|) ^ 4 := by exact_mod_cast Real.rpow_natCast (1 + |x|) 4
  rw [this]
  have : (1 / 4 : ℝ) * -4 = -1 := by norm_num
  rw [this, Real.rpow_neg_one]; norm_num; ring

noncomputable def mu : Measure ℝ := powerLaw rho 4

lemma mu_eq : mu = volume.withDensity fun x => ENNReal.ofReal (dens x) := by
  unfold mu powerLaw; simp only [rho_pow]

lemma dens_cont : Continuous dens := by
  unfold dens
  exact continuous_const.div (by fun_prop) fun x => by positivity

lemma dens_nonneg (x : ℝ) : 0 ≤ dens x := by unfold dens; positivity

/-! ### integrals on half lines -/

lemma tail_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun x : ℝ => -(1 / 2) / (1 + x) ^ 3) (3 / 2 / (1 + x) ^ 4) x := by
  have h1 : (1 + x) ≠ 0 := by positivity
  have h := (((hasDerivAt_id x).const_add 1).pow 3).inv (pow_ne_zero 3 h1)
  have h2 := h.const_mul (-(1 / 2) : ℝ)
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp; field_simp
  · filter_upwards with y; simp [div_eq_mul_inv]

lemma sq_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun x : ℝ => (1 / 2) * (x / (1 + x)) ^ 3) (3 / 2 * x ^ 2 / (1 + x) ^ 4) x := by
  have h1 : (1 + x) ≠ 0 := by positivity
  have h := ((hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) h1).pow 3
  have h2 := h.const_mul (1 / 2 : ℝ)
  refine h2.congr_deriv ?_
  simp; field_simp

lemma tail_lim : Tendsto (fun x : ℝ => -(1 / 2) / (1 + x) ^ 3) atTop (𝓝 0) := by
  refine Tendsto.const_div_atTop ?_ _
  exact (tendsto_pow_atTop (by norm_num)).comp (tendsto_atTop_add_const_left _ _ tendsto_id)

lemma sq_lim : Tendsto (fun x : ℝ => (1 / 2) * (x / (1 + x)) ^ 3) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun x : ℝ => x / (1 + x)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => 1 - 1 / (1 + x)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    have : (1 + x) ≠ 0 := by positivity
    field_simp; ring
  simpa using (h.pow 3).const_mul (1 / 2 : ℝ)

lemma tail_int {M : ℝ} (hM : 0 ≤ M) :
    IntegrableOn dens (Ioi M) ∧ ∫ x in Ioi M, dens x = (1 / 2) / (1 + M) ^ 3 := by
  have he : ∀ x ∈ Ioi M, dens x = 3 / 2 / (1 + x) ^ 4 := by
    intro x hx; unfold dens; rw [abs_of_pos (lt_of_le_of_lt hM hx)]
  have hd : ∀ x ∈ Ici M, HasDerivAt (fun x : ℝ => -(1 / 2) / (1 + x) ^ 3) (3 / 2 / (1 + x) ^ 4) x :=
    fun x hx => tail_deriv (hM.trans hx)
  have hn : ∀ x ∈ Ioi M, 0 ≤ 3 / 2 / (1 + x) ^ 4 := fun x hx => by
    have : 0 < x := lt_of_le_of_lt hM hx
    positivity
  constructor
  · exact (integrableOn_congr_fun he measurableSet_Ioi).2 (integrableOn_Ioi_deriv_of_nonneg' hd hn tail_lim)
  · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_of_hasDerivAt_of_nonneg' hd hn tail_lim]
    ring

lemma sq_int : IntegrableOn (fun x => x ^ 2 * dens x) (Ioi 0) ∧ ∫ x in Ioi 0, x ^ 2 * dens x = 1 / 2 := by
  have he : ∀ x ∈ Ioi (0:ℝ), x ^ 2 * dens x = 3 / 2 * x ^ 2 / (1 + x) ^ 4 := by
    intro x hx; unfold dens; rw [abs_of_pos hx]; ring
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun x : ℝ => (1 / 2) * (x / (1 + x)) ^ 3)
    (3 / 2 * x ^ 2 / (1 + x) ^ 4) x := fun x hx => sq_deriv hx
  have hn : ∀ x ∈ Ioi (0:ℝ), 0 ≤ 3 / 2 * x ^ 2 / (1 + x) ^ 4 := fun x hx => by
    have : 0 < x := hx
    positivity
  constructor
  · exact (integrableOn_congr_fun he measurableSet_Ioi).2 (integrableOn_Ioi_deriv_of_nonneg' hd hn sq_lim)
  · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_of_hasDerivAt_of_nonneg' hd hn sq_lim]
    norm_num

lemma even_int {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (h : IntegrableOn f (Ioi 0)) : Integrable f := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  refine ⟨?_, h⟩
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  have h1 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Ioi 0)).2 h
  have h2 : (Neg.neg ⁻¹' Ioi (0:ℝ)) = Iio 0 := by ext x; simp
  rw [h2] at h1
  exact h1.congr_fun (fun x _ => he x) measurableSet_Iio

lemma dens_even (x : ℝ) : dens (-x) = dens x := by unfold dens; rw [abs_neg]

lemma dens_integrable : Integrable dens := even_int dens_even (tail_int le_rfl).1

lemma sq_integrable : Integrable (fun x => x ^ 2 * dens x) :=
  even_int (fun x => by rw [dens_even]; ring) sq_int.1

lemma dens_total : ∫ x, dens x = 1 := by
  have h := integral_comp_abs (f := dens)
  have : (fun x => dens |x|) = dens := by ext x; unfold dens; rw [abs_abs]
  rw [this, (tail_int le_rfl).2] at h
  rw [h]; norm_num

lemma sq_total : ∫ x, x ^ 2 * dens x = 1 := by
  have h := integral_comp_abs (f := fun x => x ^ 2 * dens x)
  have : (fun x => |x| ^ 2 * dens |x|) = fun x => x ^ 2 * dens x := by
    ext x; unfold dens; rw [abs_abs, sq_abs]
  rw [this, sq_int.2] at h
  rw [h]; norm_num

instance mu_prob : IsProbabilityMeasure mu := by
  constructor
  rw [mu_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal dens_integrable (ae_of_all _ dens_nonneg), dens_total,
    ENNReal.ofReal_one]

lemma mu_integral (f : ℝ → ℝ) : ∫ x, f x ∂mu = ∫ x, f x * dens x := by
  rw [mu_eq, integral_withDensity_eq_integral_toReal_smul (by exact dens_cont.measurable.ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [ENNReal.toReal_ofReal (dens_nonneg x), mul_comm]

lemma mu_neg : MeasurePreserving (fun x : ℝ => -x) mu mu := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, mu_eq, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage hs
    (f := fun x => ENNReal.ofReal (dens x)) dens_cont.measurable.ennreal_ofReal
  rw [← h]; simp only [dens_even]

lemma mu_mean : ∫ x, x ∂mu = 0 := by
  have h := mu_neg.integral_comp (Homeomorph.neg ℝ).measurableEmbedding (fun x => x)
  rw [integral_neg] at h; linarith

lemma mu_memLp : MemLp id 2 mu := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, mu_eq,
    integrable_withDensity_iff dens_cont.measurable.ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine sq_integrable.congr (ae_of_all _ fun x => ?_)
  simp [ENNReal.toReal_ofReal (dens_nonneg x)]

lemma mu_tail {M : ℝ} (hM : 0 ≤ M) : mu.real (Ioi M) = (1 / 2) / (1 + M) ^ 3 := by
  rw [Measure.real, mu_eq, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (tail_int hM).1 (ae_of_all _ dens_nonneg), (tail_int hM).2,
    ENNReal.toReal_ofReal (by positivity)]

/-! ### one large summand -/

noncomputable abbrev PP (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => mu

lemma single_big (n : ℕ) (M : ℝ) (i : Fin n) : (PP n).real {x | M < x i} = mu.real (Ioi M) := by
  have h := (measurePreserving_eval (fun _ : Fin n => mu) i).measure_preimage
    (measurableSet_Ioi (a := M)).nullMeasurableSet
  rw [Measure.real, Measure.real, ← h]; rfl

lemma two_big (n : ℕ) (M : ℝ) {i j : Fin n} (hij : i ≠ j) :
    (PP n).real {x | M < x i ∧ M < x j} = mu.real (Ioi M) ^ 2 := by
  classical
  have : {x : Fin n → ℝ | M < x i ∧ M < x j} =
      Set.pi univ fun k => if k = i ∨ k = j then Ioi M else univ := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_pi]
    constructor
    · rintro ⟨h1, h2⟩ k _
      split_ifs with h
      · rcases h with rfl | rfl <;> assumption
      · trivial
    · intro h
      have h1 := h i trivial; have h2 := h j trivial
      simp at h1 h2
      exact ⟨h1, h2⟩
  rw [Measure.real, this, Measure.pi_pi]
  have h2 : ∀ k, mu (if k = i ∨ k = j then Ioi M else univ) = if k ∈ ({i, j} : Finset (Fin n)) then mu (Ioi M) else 1 := by
    intro k
    by_cases h : k = i ∨ k = j
    · rw [if_pos h, if_pos (by simpa using h)]
    · rw [if_neg h, if_neg (by simpa using h), measure_univ]
  simp only [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_pair hij, ENNReal.toReal_pow]; rfl

def rest {n : ℕ} (i : Fin n) (x : Fin n → ℝ) : ℝ := ∑ j ∈ Finset.univ.erase i, x j

lemma rest_meas {n : ℕ} (i : Fin n) : Measurable (rest i) := by unfold rest; fun_prop

lemma half (n : ℕ) (M : ℝ) (i : Fin n) :
    mu.real (Ioi M) ≤ 2 * (PP n).real {x | M < x i ∧ 0 ≤ rest i x} := by
  classical
  let R : (Fin n → ℝ) → (Fin n → ℝ) := fun x j => (if j = i then (fun y => y) else (fun y : ℝ => -y)) (x j)
  have hR : MeasurePreserving R (PP n) (PP n) := by
    refine measurePreserving_pi _ _ fun j => ?_
    by_cases h : j = i
    · simp only [h, if_true]; exact MeasurePreserving.id _
    · simp only [h, if_false]; exact mu_neg
  set E : Set (Fin n → ℝ) := {x | M < x i ∧ 0 ≤ rest i x} with hE
  have hEm : MeasurableSet E :=
    (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le measurable_const (rest_meas i))
  have h1 : (PP n).real (R ⁻¹' E) = (PP n).real E := by
    rw [Measure.real, hR.measure_preimage hEm.nullMeasurableSet]; rfl
  have hsub : {x : Fin n → ℝ | M < x i} ⊆ E ∪ R ⁻¹' E := by
    intro x hx
    by_cases h : 0 ≤ rest i x
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨by simpa [R] using hx, ?_⟩
      have : rest i (R x) = -rest i x := by
        unfold rest
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [R, Finset.ne_of_mem_erase hj]
      rw [this]; linarith
  have h2 := (measureReal_mono hsub (measure_ne_top (PP n) _)).trans (measureReal_union_le _ _)
  rw [single_big, h1] at h2
  linarith

lemma sum_big (n : ℕ) (M : ℝ) (hnp : n * mu.real (Ioi M) ≤ 1 / 4) :
    n * mu.real (Ioi M) / 4 ≤ (PP n).real {x | M < ∑ i, x i} := by
  classical
  set p := mu.real (Ioi M) with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  let E : Fin n → Set (Fin n → ℝ) := fun i => {x | M < x i ∧ 0 ≤ rest i x}
  let B : Fin n → Set (Fin n → ℝ) := fun i => ⋃ j ∈ Finset.univ.erase i, {x | M < x i ∧ M < x j}
  have hEm : ∀ i, MeasurableSet (E i) := fun i =>
    (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le measurable_const (rest_meas i))
  have hBm : ∀ i, MeasurableSet (B i) := fun i => Finset.measurableSet_biUnion _ fun j _ =>
    (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply j))
  have hB : ∀ i, (PP n).real (B i) ≤ n * p ^ 2 := by
    intro i
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have : ∀ j ∈ Finset.univ.erase i, (PP n).real {x | M < x i ∧ M < x j} = p ^ 2 := fun j hj =>
      two_big n M (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Finset.card_le_univ (Finset.univ.erase i)
    simp at this ⊢
  have hD : ∀ i, p / 4 ≤ (PP n).real (E i \ B i) := by
    intro i
    have h1 := half n M i
    have h2 : (PP n).real (E i) ≤ (PP n).real (E i \ B i) + (PP n).real (B i) := by
      refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
      intro x hx
      by_cases h : x ∈ B i
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have h3 := hB i
    have h4 : n * p ^ 2 ≤ p / 4 := by nlinarith
    have h1' : p ≤ 2 * (PP n).real (E i) := h1
    linarith
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) fun i => E i \ B i := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    exact hx.2 (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩))
      ⟨hx.1.1, hy.1.1⟩)
  have hU := measureReal_biUnion_finset (μ := PP n) hdis (fun i _ => (hEm i).diff (hBm i))
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin n)), E i \ B i) ⊆ {x | M < ∑ i, x i} := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, _, hx, _⟩ := hx
    have h1 : ∑ j, x j = x i + rest i x := (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    show M < ∑ i, x i
    rw [h1]; linarith [hx.1, hx.2]
  have h5 := measureReal_mono hsub (measure_ne_top (PP n) _)
  rw [hU] at h5
  have h6 : ∑ i : Fin n, p / 4 ≤ ∑ i, (PP n).real (E i \ B i) := Finset.sum_le_sum fun i _ => hD i
  simp at h6
  linarith

/-! ### transport -/

lemma gauss_tail {T : ℝ} (hT : 0 ≤ T) : (gaussianReal 0 1).real (Ici T) ≤ Real.exp (-T ^ 2 / 2) := by
  have h : HasSubgaussianMGF id 1 (gaussianReal 0 1) := by
    refine ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => ?_⟩
    rw [mgf_id_gaussianReal]; simp
  have := h.measure_ge_le hT
  have e : {ω : ℝ | T ≤ id ω} = Ici T := rfl
  rw [e] at this
  simpa using this

lemma cost_ge {ν γ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure γ] {π : Measure (ℝ × ℝ)}
    (h1 : π.map Prod.fst = ν) (h2 : π.map Prod.snd = γ) {T : ℝ} (hT : 0 < T) :
    ENNReal.ofReal (T ^ 2 * (ν.real (Ioi (2 * T)) - γ.real (Ici T))) ≤
      ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π := by
  have hν : ν (Ioi (2 * T)) = π {z | 2 * T < z.1} := by
    rw [← h1, Measure.map_apply measurable_fst measurableSet_Ioi]; rfl
  have hγ : γ (Ici T) = π {z | T ≤ z.2} := by
    rw [← h2, Measure.map_apply measurable_snd measurableSet_Ici]; rfl
  have hsub : {z : ℝ × ℝ | 2 * T < z.1} ⊆
      {z | ENNReal.ofReal (T ^ 2) ≤ ENNReal.ofReal ((z.1 - z.2) ^ 2)} ∪ {z | T ≤ z.2} := by
    intro z hz
    by_cases h : T ≤ z.2
    · exact Or.inr h
    · left
      have hz' : 2 * T < z.1 := hz
      push Not at h
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((z.1 - z.2) ^ 2) := by fun_prop
  have h3 := mul_meas_ge_le_lintegral (μ := π) hm (ENNReal.ofReal (T ^ 2))
  have h4 := (measure_mono (μ := π) hsub).trans (measure_union_le _ _)
  rw [← hν, ← hγ] at h4
  refine le_trans ?_ h3
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [ENNReal.ofReal_sub _ measureReal_nonneg, Measure.real, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact tsub_le_iff_right.2 h4

lemma law_ge {n : ℕ} (hn : 0 < n) (T : ℝ) :
    (normalizedSumLaw mu n).real (Ioi (2 * T)) = (PP n).real {x | 2 * T * Real.sqrt n < ∑ i, x i} := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [Measure.real, normalizedSumLaw, Measure.map_apply (by fun_prop) measurableSet_Ioi, Measure.real]
  congr 2
  ext x
  simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
  rw [inv_mul_eq_div, lt_div_iff₀ hs]

instance law_prob (n : ℕ) : IsProbabilityMeasure (normalizedSumLaw mu n) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

/-- the analytic comparison, in the variable `w = n^(1/6)` -/
lemma analytic (C : ℝ) : ∀ᶠ w : ℝ in atTop,
    C * (w ^ 6)⁻¹ < w * (w ^ 6 * ((1 / 2) / (1 + 2 * Real.sqrt w * w ^ 3) ^ 3) / 4 - Real.exp (-w / 2)) := by
  have h1 : Tendsto (fun w : ℝ => w ^ 5 * Real.exp (-(1 / 2) * w)) atTop (𝓝 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (1 / 2) (by norm_num)
    refine this.congr fun w => ?_
    congr 1; exact_mod_cast Real.rpow_natCast w 5
  have h2 : Tendsto (fun w : ℝ => C / w ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h3 := (h1.add h2).eventually_lt_const (show (0:ℝ) + 0 < 1 / 216 by norm_num)
  filter_upwards [h3, eventually_ge_atTop 1] with w hw hw1
  have hw0 : 0 < w := by linarith
  set s := Real.sqrt w with hs
  have hs2 : s ^ 2 = w := Real.sq_sqrt hw0.le
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hw1
  have hsw : s ≤ w := by nlinarith
  have hb : (1 + 2 * s * w ^ 3) ^ 3 ≤ 27 * w ^ 11 := by
    have : 1 ≤ s * w ^ 3 := one_le_mul_of_one_le_of_one_le hs1 (one_le_pow₀ hw1)
    calc (1 + 2 * s * w ^ 3) ^ 3 ≤ (3 * (s * w ^ 3)) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity); linarith
      _ = 27 * (s ^ 2 * s * w ^ 9) := by ring
      _ ≤ 27 * (w * w * w ^ 9) := by rw [hs2]; gcongr
      _ = 27 * w ^ 11 := by ring
  have hc : 1 / (54 * w ^ 11) ≤ (1 / 2) / (1 + 2 * s * w ^ 3) ^ 3 := by
    rw [div_div, div_le_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
    linarith
  have hd : w ^ 6 * (1 / (54 * w ^ 11)) / 4 ≤ w ^ 6 * ((1 / 2) / (1 + 2 * s * w ^ 3) ^ 3) / 4 := by gcongr
  have he : w * (w ^ 6 * (1 / (54 * w ^ 11)) / 4 - Real.exp (-w / 2))
      = (1 / 216 - w ^ 5 * Real.exp (-(1 / 2) * w)) / w ^ 4 := by
    have : -(1 / 2) * w = -w / 2 := by ring
    rw [this]; field_simp; ring
  have hf : C * (w ^ 6)⁻¹ = (C / w ^ 2) / w ^ 4 := by field_simp
  calc C * (w ^ 6)⁻¹ = (C / w ^ 2) / w ^ 4 := hf
    _ < (1 / 216 - w ^ 5 * Real.exp (-(1 / 2) * w)) / w ^ 4 := by
        apply div_lt_div_of_pos_right _ (by positivity); linarith
    _ = _ := he.symm
    _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hw0.le; linarith

lemma W2_big (C : ℝ) : ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (C * Real.sqrt (1 / n)) < W2 (normalizedSumLaw mu n) (gaussianReal 0 1) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (analytic (C ^ 2)), ht.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with n hn hw1 hn0
  set w := (n : ℝ) ^ (1 / 6 : ℝ) with hw
  have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
  have hw0 : 0 < w := by linarith
  have hw6 : w ^ 6 = n := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hn0'.le]; norm_num
  set s := Real.sqrt w with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hw0
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hw1
  have hs2 : s ^ 2 = w := Real.sq_sqrt hw0.le
  have hsn : Real.sqrt n = w ^ 3 := by
    rw [← hw6, show w ^ 6 = (w ^ 3) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hM : 0 ≤ 2 * s * w ^ 3 := by positivity
  have hnp : (n : ℝ) * mu.real (Ioi (2 * s * w ^ 3)) ≤ 1 / 4 := by
    rw [mu_tail hM, ← hw6]
    have h1 : 8 * w ^ 6 ≤ (1 + 2 * s * w ^ 3) ^ 3 := by
      have h2 : 2 * w ^ 3 ≤ 1 + 2 * s * w ^ 3 := by
        have : w ^ 3 ≤ s * w ^ 3 := le_mul_of_one_le_left (by positivity) hs1
        linarith
      calc 8 * w ^ 6 ≤ 8 * w ^ 9 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by norm_num)) (by norm_num)
        _ = (2 * w ^ 3) ^ 3 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 3
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hbig := sum_big n _ hnp
  rw [← hsn, ← law_ge hn0 s, hsn, mu_tail hM] at hbig
  have hga := gauss_tail hs0.le
  rw [hs2] at hga
  set a := s ^ 2 * ((normalizedSumLaw mu n).real (Ioi (2 * s)) - (gaussianReal 0 1).real (Ici s)) with ha
  have hCa : C ^ 2 * (n : ℝ)⁻¹ < a := by
    rw [← hw6] at hbig ⊢
    refine hn.trans_le ?_
    rw [ha, hs2]
    exact mul_le_mul_of_nonneg_left (by linarith) hw0.le
  have hinf : ENNReal.ofReal a ≤ ⨅ (π : Measure (ℝ × ℝ)) (_ : π.map Prod.fst = normalizedSumLaw mu n ∧
      π.map Prod.snd = gaussianReal 0 1), ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π :=
    le_iInf₂ fun π hπ => cost_ge hπ.1 hπ.2 hs0
  have h0 : 0 ≤ C ^ 2 * (n : ℝ)⁻¹ := by positivity
  have hlt : ENNReal.ofReal (C ^ 2 * (n : ℝ)⁻¹) < ENNReal.ofReal a :=
    (ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt hCa)).2 hCa
  have h1 := ENNReal.rpow_lt_rpow (hlt.trans_le hinf) (show (0:ℝ) < 1 / 2 by norm_num)
  refine lt_of_le_of_lt ?_ h1
  rw [ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq_eq_abs, one_div]
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)

lemma rho_convex : ConvexOn ℝ Set.univ rho := by
  have h : ConvexOn ℝ Set.univ fun x : ℝ => 1 + |x| :=
    (convexOn_const 1 convex_univ).add (convexOn_norm convex_univ)
  exact h.smul (by positivity : (0:ℝ) ≤ (2 / 3 : ℝ) ^ (1 / 4 : ℝ))

end HeavyCLT

open HeavyCLT MeasureTheory OMA.S_arxiv_2103_00913_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00913_c2.main := by
  refine ⟨rho, 4, ?_, rho_convex, ?_, by norm_num, mu_prob, mu_memLp, mu_mean, ?_, W2_big⟩
  · unfold rho; fun_prop
  · intro x; unfold rho; positivity
  · exact (mu_integral fun x => x ^ 2).trans sq_total
