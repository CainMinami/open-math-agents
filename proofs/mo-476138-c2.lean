import OMAStatements.S_mo_476138_c2

open MeasureTheory Set Filter OMA.S_mo_476138_c2
open scoped ENNReal

private instance : SFinite fiber := by unfold fiber; infer_instance

private lemma fiberTranslate (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    fiber ((fun t => a + t) ⁻¹' s) = ENNReal.ofReal (Real.exp a) * fiber s := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) := by fun_prop
  unfold fiber
  rw [withDensity_apply _ (hs.preimage (by fun_prop)), withDensity_apply _ hs,
    ← (measurePreserving_add_left volume a).setLIntegral_comp_preimage hs hm,
    ← lintegral_const_mul _ (show Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(a + t)))) by fun_prop)]
  apply lintegral_congr
  intro t
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show a + -(a + t) = -t by ring]

private lemma ray : fiber (Ioi 0) = 1 := by
  unfold fiber
  rw [withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (ae_of_all _ fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

variable {G X : Type} [Group G] [MeasurableSpace X] [MulAction G X]
  {μ : Measure X} {a : G → X → ℝ}

private lemma skewMap (g : G) (hg : Measurable (fun x : X => g • x))
    (ha : Measurable (a g)) :
    (μ.prod fiber).map (skew a g) =
    ((μ.withDensity (fun x => ENNReal.ofReal (Real.exp (a g x)))).map
      (fun x => g • x)).prod fiber := by
  have hm : Measurable (skew a g) :=
    (hg.comp measurable_fst).prodMk ((ha.comp measurable_fst).add measurable_snd)
  ext s hs
  have hf := measurable_measure_prodMk_left (ν := fiber) hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm), Measure.prod_apply hs,
    lintegral_map hf hg, lintegral_withDensity_eq_lintegral_mul μ (ha.exp.ennreal_ofReal) (show Measurable (fun x : X => fiber (Prod.mk (g • x) ⁻¹' s)) from hf.comp hg)]
  apply lintegral_congr
  intro x
  exact fiberTranslate (a g x) (s := Prod.mk (g • x) ⁻¹' s) (measurable_prodMk_left hs)

private lemma preserving_iff (g : G) (hg : ∀ k : G, Measurable (fun x : X => k • x))
    (ha : Measurable (a g)) :
    MeasurePreserving (skew a g) (μ.prod fiber) (μ.prod fiber) ↔
      μ.map (fun x : X => g⁻¹ • x) =
        μ.withDensity (fun x => ENNReal.ofReal (Real.exp (a g x))) := by
  constructor
  · intro h
    have hp := h.map_eq
    rw [skewMap g (hg g) ha] at hp
    have he : (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (a g x)))).map
        (fun x => g • x) = μ := by
      ext s hs
      have heq := congrArg (fun m : Measure (X × ℝ) => m (s ×ˢ Ioi 0)) hp
      simpa only [Measure.prod_prod, ray, mul_one] using heq
    conv_lhs => rw [← he]
    rw [Measure.map_map (hg g⁻¹) (hg g)]
    simp [Function.comp_def]
  · intro h
    refine ⟨((hg g).comp measurable_fst).prodMk ((ha.comp measurable_fst).add measurable_snd), ?_⟩
    rw [skewMap g (hg g) ha, ← h, Measure.map_map (hg g) (hg g⁻¹)]
    simp [Function.comp_def]

theorem OMA.solution : type_of% @OMA.S_mo_476138_c2.main := by
  intro G X _ _ _ _ μ _ α τ hns hα hτ hrn hdiff _hinv
  obtain ⟨g, hne⟩ := hdiff
  have hg : ∀ k : G, Measurable (fun x : X => k • x) := fun k => (hns k).measurable
  have hma := (preserving_iff g hg (hα.1 g)).mpr (hrn g)
  have hmt : Measurable (skew τ g) :=
    ((hg g).comp measurable_fst).prodMk (((hτ.1 g).comp measurable_fst).add measurable_snd)
  have hn : ¬ MeasurePreserving (skew τ g) (μ.prod fiber) (μ.prod fiber) := by
    intro ht
    have hd := ((preserving_iff g hg (hτ.1 g)).mp ht).symm.trans (hrn g)
    have he := (withDensity_eq_iff_of_sigmaFinite
      (Measurable.aemeasurable ((hτ.1 g).exp.ennreal_ofReal))
      (Measurable.aemeasurable ((hα.1 g).exp.ennreal_ofReal))).mp hd
    apply hne
    filter_upwards [he] with x hx
    exact Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff
      (Real.exp_pos _).le (Real.exp_pos _).le).mp hx)
  constructor
  · exact ⟨g, fun he => hn (hma.congr hmt he.symm)⟩
  · rintro ⟨e, d, he, _, _, _, _, h⟩
    have hc := (he.comp hma).congr (hmt.comp he.measurable) (h g)
    have ht := hc.map_of_comp hmt he.measurable
    rw [he.map_eq] at ht
    exact hn ht
