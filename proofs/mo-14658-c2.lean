import OMAStatements.S_mo_14658_c2

open MeasureTheory Set Filter Topology OMA.S_mo_14658_c2
open scoped ENNReal
noncomputable section

private lemma projection (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (F : Measure ℝ) [IsProbabilityMeasure F] (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    (g : ℝ → ℂ)
    (hg : ∀ t, g t = ∫ p, Complex.exp ((t : ℂ) * f p * Complex.I) ∂μ) :
    μ.map f = F ↔ ∀ t, g t = charFun F t := by
  have e (t : ℝ) : g t = charFun (μ.map f) t := by
    rw [hg, charFun_apply_real, integral_map hf.aemeasurable (by fun_prop)]
  constructor
  · intro h t
    rw [e, h]
  · intro h
    apply Measure.ext_of_charFun
    exact funext fun t ↦ (e t).symm.trans (h t)

private lemma rect_ext (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x y : ℝ, μ (Iic x ×ˢ Iic y) = ν (Iic x ×ˢ Iic y)) : μ = ν := by
  apply Measure.ext_prod
  intro s t hs ht
  have e (y : ℝ) :
      (μ.restrict (Prod.snd ⁻¹' Iic y)).map Prod.fst =
      (ν.restrict (Prod.snd ⁻¹' Iic y)).map Prod.fst := by
    apply Measure.ext_of_Iic
    intro x
    simp only [Measure.map_apply measurable_fst measurableSet_Iic,
      Measure.restrict_apply (measurable_fst measurableSet_Iic)]
    exact h x y
  have k : (μ.restrict (Prod.fst ⁻¹' s)).map Prod.snd =
      (ν.restrict (Prod.fst ⁻¹' s)).map Prod.snd := by
    apply Measure.ext_of_Iic
    intro y
    have r := congrArg (fun m : Measure ℝ ↦ m s) (e y)
    simp only [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)] at r
    simp only [Measure.map_apply measurable_snd measurableSet_Iic,
      Measure.restrict_apply (measurable_snd measurableSet_Iic), inter_comm _ (Prod.fst ⁻¹' s)]
    exact r
  have r := congrArg (fun m : Measure ℝ ↦ m t) k
  simp only [Measure.map_apply measurable_snd ht, Measure.restrict_apply (measurable_snd ht),
    inter_comm _ (Prod.fst ⁻¹' s)] at r
  exact r

private def cross (m : Measure (ℝ × ℝ)) (d t : ℝ) :=
  m {p | p.1 ≤ t ∧ t < p.2 + d}

private lemma slicing (m : Measure (ℝ × ℝ)) [IsFiniteMeasure m] (d : ℝ) :
    Measurable (cross m d) ∧
    (∫⁻ t, cross m d t) =
      ∫⁻ z, ENNReal.ofReal (d - z) ∂(m.map fun p ↦ p.1 - p.2) := by
  let s : Set (ℝ × ℝ × ℝ) := {q | q.2.1 ≤ q.1 ∧ q.1 < q.2.2 + d}
  have hs : MeasurableSet s := by
    change MeasurableSet ({q : ℝ × ℝ × ℝ | q.2.1 ≤ q.1} ∩ {q | q.1 < q.2.2 + d})
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))
  refine ⟨measurable_measure_prodMk_left hs, ?_⟩
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  change (∫⁻ t, m (Prod.mk t ⁻¹' s)) = _
  rw [← Measure.prod_apply hs, Measure.prod_apply_symm hs]
  apply lintegral_congr
  intro p
  change volume (Ico p.1 (p.2 + d)) = _
  rw [Real.volume_Ico, show p.2 + d - p.1 = d - (p.1 - p.2) by ring]

private lemma cross_eq (m : Measure (ℝ × ℝ)) [IsFiniteMeasure m] (d t : ℝ) :
    cross m d t = m (Prod.fst ⁻¹' Iic t) - m (Iic t ×ˢ Iic (t-d)) := by
  have e : {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 + d} =
      (Prod.fst ⁻¹' Iic t) \ (Iic t ×ˢ Iic (t-d)) := by
    ext p
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_preimage, mem_Iic, mem_prod]
    rw [← sub_lt_iff_lt_add]
    simp only [not_and, not_le]; tauto
  unfold cross
  rw [e]
  exact measure_sdiff (fun _ h ↦ h.1)
    (measurableSet_Iic.prod measurableSet_Iic).nullMeasurableSet (measure_ne_top _ _)

private lemma diagLimit (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (x d : ℝ) (h : ∀ᵐ t : ℝ, ν (Iic t ×ˢ Iic (t-d)) = μ (Iic t ×ˢ Iic (t-d))) :
    ν (Iic x ×ˢ Iic (x-d)) ≤ μ (Iic x ×ˢ Iic (x-d)) := by
  let s := fun t : ℝ ↦ Iic t ×ˢ Iic (t-d)
  have mono : Monotone s := fun _ _ hab _ hp ↦
    ⟨hp.1.trans hab, hp.2.trans (sub_le_sub hab le_rfl)⟩
  have e : (⋂ t > x, s t) = s x := by
    refine le_antisymm ?_ (subset_iInter₂ fun t ht ↦ mono ht.le)
    intro p hp
    simp only [mem_iInter, s, mem_prod, mem_Iic] at hp
    constructor
    · exact le_of_forall_gt_imp_ge_of_dense fun t ht ↦ (hp t ht).1
    · exact le_sub_iff_add_le.mpr (le_of_forall_gt_imp_ge_of_dense fun t ht ↦
        le_sub_iff_add_le.mp (hp t ht).2)
  have lim := tendsto_measure_biInter_gt (μ := μ) (s := s) (a := x)
    (fun _ _ ↦ (measurableSet_Iic.prod measurableSet_Iic).nullMeasurableSet)
    (fun _ _ _ hij ↦ mono hij) ⟨x+1, by linarith, measure_ne_top _ _⟩
  rw [e] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t (ht : x < t)
  have fr : ∃ᵐ r : ℝ, r ∈ Ioo x t :=
    frequently_ae_mem_iff.mpr (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne')
  obtain ⟨r, hr, he⟩ := (fr.and_eventually h).exists
  exact (measure_mono (mono hr.1.le) : ν (s x) ≤ ν (s r)).trans
    (he.le.trans (measure_mono (mono hr.2.le)))

private lemma ordered (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : μ.map Prod.fst = ν.map Prod.fst)
    (hs : μ.map (fun p ↦ p.1 - p.2) = ν.map (fun p ↦ p.1 - p.2))
    (hi : Integrable (fun p ↦ max (p.2 - p.1) 0) μ)
    (ho : ∀ x y : ℝ, μ (Iic x ×ˢ Iic y) ≤ ν (Iic x ×ˢ Iic y)) : μ = ν := by
  apply rect_ext
  intro x y
  refine le_antisymm (ho x y) ?_
  let d := x - y
  have he (t : ℝ) : ν (Prod.fst ⁻¹' Iic t) = μ (Prod.fst ⁻¹' Iic t) := by
    rw [← Measure.map_apply measurable_fst measurableSet_Iic, ← hx,
      Measure.map_apply measurable_fst measurableSet_Iic]
  have le : cross ν d ≤ᵐ[volume] cross μ d := by
    refine Eventually.of_forall fun t ↦ ?_
    rw [cross_eq, cross_eq, he]
    exact tsub_le_tsub_left (ho _ _) _
  have eq : (∫⁻ t, cross μ d t) = ∫⁻ t, cross ν d t := by
    rw [(slicing μ d).2, (slicing ν d).2, hs]
  have fin : (∫⁻ t, cross ν d t) ≠ ∞ := by
    rw [← eq, (slicing μ d).2, lintegral_map (by fun_prop) (by fun_prop)]
    have h := (integrable_const (μ := μ) |d|).add hi
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono ?_) h.hasFiniteIntegral)
    intro p
    simp only [Real.enorm_eq_ofReal_abs, Pi.add_apply]
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (by linarith [le_abs_self d, le_max_left (p.2 - p.1) (0 : ℝ)]) (le_abs_self _)
  have ae := ae_eq_of_ae_le_of_lintegral_le le fin (slicing μ d).1.aemeasurable eq.le
  suffices ν (Iic x ×ˢ Iic (x-d)) ≤ μ (Iic x ×ˢ Iic (x-d)) by
    rwa [show x-d = y by unfold d; ring] at this
  apply diagLimit
  filter_upwards [ae] with t ht
  rw [cross_eq, cross_eq, he] at ht
  apply (ENNReal.sub_right_inj (measure_ne_top μ (Prod.fst ⁻¹' Iic t)) _ _).mp ht
  · rw [← he]
    exact measure_mono fun _ h ↦ h.1
  · exact measure_mono fun _ h ↦ h.1

private def piece (a b : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) (1/3))).map fun t ↦ (t+a, t+b)

private lemma coord (a : ℝ) :
    (volume.restrict (Ioc (0 : ℝ) (1/3))).map (fun t ↦ t+a) =
      volume.restrict (Ioc a (1/3+a)) := by
  have e : (fun t ↦ t+a) ⁻¹' Ioc a (1/3+a) = Ioc 0 (1/3) := by
    ext t
    simp
  rw [← e, ← Measure.restrict_map (by fun_prop) measurableSet_Ioc, map_add_right_eq_self]

private lemma uniform :
    volume.restrict (Ioc (0 : ℝ) (1/3+0)) + volume.restrict (Ioc (1/3) (1/3+1/3)) +
      volume.restrict (Ioc (2/3) (1/3+2/3)) = volume.restrict (Ioc 0 1) := by
  rw [add_zero, show (1:ℝ)/3+1/3 = 2/3 by norm_num, show (1:ℝ)/3+2/3 = 1 by norm_num,
    ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num),
    ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]

private lemma spread (a b : ℝ) :
    (piece a b).map (fun p ↦ p.1 - p.2) =
      (volume.restrict (Ioc (0 : ℝ) (1/3))).map (fun _ ↦ a-b) := by
  unfold piece
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext t
  simp

private lemma mix_map {A B : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    {m : Measure ℝ} (ha : A.map f = m) (hb : B.map f = m)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : (blend A B u).map f = m := by
  rw [blend, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul, ha, hb,
    ← add_smul, ← ENNReal.ofReal_add hu.1 (sub_nonneg.mpr hu.2), show u + (1-u) = 1 by ring,
    ENNReal.ofReal_one, one_smul]

private lemma piece_mass (a b : ℝ) 
    (h : 1/3 ≤ a ∨ 1/3 ≤ b) :
    piece a b (Iic (1/3) ×ˢ Iic (1/3)) = 0 := by
  rw [piece, Measure.map_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic),
    Measure.restrict_apply (by measurability)]
  convert measure_empty (μ := (volume : Measure ℝ)) using 2
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_Ioc, notMem_empty, iff_false]
  rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  rcases h with h|h <;> linarith

private lemma exampleFamily :
    ∃ (A B : Measure (ℝ × ℝ)) (S : Measure ℝ),
      InjOn (blend A B) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsProbabilityMeasure (blend A B u) ∧
        (blend A B u).map Prod.fst = volume.restrict (Ioc 0 1) ∧
        (blend A B u).map Prod.snd = volume.restrict (Ioc 0 1) ∧
        (blend A B u).map (fun p ↦ p.1 - p.2) = S := by
  let A := piece 0 0 + piece (1/3) (2/3) + piece (2/3) (1/3)
  let B := piece 0 (1/3) + piece (1/3) 0 + piece (2/3) (2/3)
  let U := volume.restrict (Ioc (0 : ℝ) 1)
  have fx (a b : ℝ) : (piece a b).map Prod.fst = volume.restrict (Ioc a (1/3+a)) := by
    rw [piece, Measure.map_map measurable_fst (by fun_prop)]
    exact coord a
  have fy (a b : ℝ) : (piece a b).map Prod.snd = volume.restrict (Ioc b (1/3+b)) := by
    rw [piece, Measure.map_map measurable_snd (by fun_prop)]
    exact coord b
  have ax : A.map Prod.fst = U := by
    simp only [A, Measure.map_add _ _ measurable_fst, fx]
    exact uniform
  have bx : B.map Prod.fst = U := by
    simp only [B, Measure.map_add _ _ measurable_fst, fx]
    exact uniform
  have ay : A.map Prod.snd = U := by
    simp only [A, Measure.map_add _ _ measurable_snd, fy]
    rw [add_right_comm]
    exact uniform
  have by' : B.map Prod.snd = U := by
    simp only [B, Measure.map_add _ _ measurable_snd, fy]
    rw [add_comm _ (volume.restrict (Ioc (0:ℝ) _))]
    exact uniform
  have bs : B.map (fun p ↦ p.1 - p.2) = A.map (fun p ↦ p.1 - p.2) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := by fun_prop
    simp only [A, B, Measure.map_add _ _ hm, spread]
    norm_num
    ac_rfl
  refine ⟨A, B, A.map (fun p ↦ p.1 - p.2), ?_, ?_⟩
  · intro u hu v hv eq
    let R := Iic ((1:ℝ)/3) ×ˢ Iic ((1:ℝ)/3)
    have z : piece 0 0 R = ENNReal.ofReal (1/3) := by
      rw [piece, Measure.map_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic),
        Measure.restrict_apply (by measurability), inter_eq_self_of_subset_right]
      · simp [Real.volume_Ioc]
      · intro t ht
        simpa [R] using ht.2
    have eval (w : ℝ) : blend A B w R = ENNReal.ofReal w * ENNReal.ofReal (1/3) := by
      simp only [blend, A, B, Measure.add_apply, Measure.smul_apply, smul_eq_mul, z]
      unfold R
      simp (disch := norm_num) only [piece_mass, add_zero, mul_zero]
    have r := congrArg (fun m : Measure (ℝ × ℝ) ↦ (m R).toReal) eq
    simp only [eval, ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.1,
      ENNReal.toReal_ofReal hv.1, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/3)] at r
    linarith
  · intro u hu
    have x := mix_map measurable_fst ax bx hu
    refine ⟨⟨?_⟩, x, mix_map measurable_snd ay by' hu,
      mix_map (measurable_fst.sub measurable_snd) rfl bs hu⟩
    simpa [U, Measure.map_apply measurable_fst MeasurableSet.univ, Real.volume_Ioc] using
      congrArg (fun m : Measure ℝ ↦ m univ) x

theorem OMA.solution : type_of% @OMA.S_mo_14658_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F G S _ _ _ μ _
    refine and_congr (projection μ F _ measurable_fst _ ?_)
      (and_congr (projection μ G _ measurable_snd _ ?_)
        (projection μ S _ (measurable_fst.sub measurable_snd) _ ?_))
    · intro t
      simp [jointCF]
    · intro t
      simp [jointCF]
    · intro t
      simp [jointCF, mul_add, sub_eq_add_neg]
  · intro μ ν _ _ hx _ hs hi ho
    exact ordered μ ν hx hs hi ho
  · exact exampleFamily

