import OMAStatements.S_mo_463707_c2

open Bundle Manifold Set Filter MeasureTheory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_463707_c2.main := by
  intro E _ _ _ M N _ _ _ _ _ _ _ _ _ _ _ _ _ ε r he hsmall f hf hdf a b hab γ hγ hrad hshort
  have he' : ε < 1 := hsmall.trans_le (min_le_left _ _)
  have hf1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f := hf.of_le (by simp)
  have hγ1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b) := hγ.of_le (by simp)
  have hk : ENNReal.ofReal (1 - ε) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr he')).ne'
  have ends : ∀ x y : M, ENNReal.ofReal (1 - ε) * edist x y ≤ 0 → x = y := fun x y h => by
    simpa [he'.not_ge] using h
  -- inverse function theorem in charts
  have charts : ∀ x : M, ∃ e : OpenPartialHomeomorph M N, x ∈ e.source ∧ EqOn f e e.source ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm (f x) := fun x => by
    have := FiniteDimensional.complete ℝ E
    let A := chartAt E x
    let B := chartAt E (f x)
    let F : E → E := B ∘ f ∘ A.symm
    have ha : x ∈ A.source := mem_chart_source _ _
    have hb : f x ∈ B.source := mem_chart_source _ _
    have hF : ContDiffAt ℝ 1 F (A x) := (contMDiffAt_iff.mp (hf1 x)).2.contDiffAt (by simp)
    have hi : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) :=
      (injective_iff_map_eq_zero _).mpr fun v hv => norm_le_zero_iff.mp <|
        nonpos_of_mul_nonpos_right (by simpa [hv] using (hdf x v).1) (sub_pos.mpr he')
    let D : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x).toLinearMap
    let L := (LinearEquiv.ofInjectiveEndo D hi).toContinuousLinearEquiv
    have hD : HasFDerivAt F (L : E →L[ℝ] E) (A x) :=
      ((hf1 x).mdifferentiableAt one_ne_zero).hasMFDerivAt.2.hasFDerivAt (by simp)
    let P := hF.toOpenPartialHomeomorph F hD one_ne_zero
    have hp : A x ∈ P.source := hF.mem_toOpenPartialHomeomorph_source hD one_ne_zero
    have hpx : P (A x) = B (f x) := congrArg (B ∘ f) (A.left_inv ha)
    refine ⟨(A.trans (P.trans B.symm)).restrOpen (f ⁻¹' B.source) (B.open_source.preimage hf.continuous),
      ⟨⟨ha, hp, show P (A x) ∈ B.target from hpx ▸ B.map_source hb⟩, hb⟩, fun y hy => ?_, ?_⟩
    · change f y = B.symm (B (f (A.symm (A y))))
      rw [A.left_inv hy.1.1, B.left_inv hy.2]
    · have hP : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 P.symm (B (f x)) := by
        rw [← hpx]; exact (hF.to_localInverse hD one_ne_zero).contMDiffAt
      have hA : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 A.symm (P.symm (B (f x))) := by
        rw [← hpx, P.left_inv hp]
        exact contMDiffOn_chart_symm.contMDiffAt (A.open_target.mem_nhds (A.map_source ha))
      exact hA.comp (f := P.symm ∘ B) (f x)
        (hP.comp _ (contMDiffOn_chart.contMDiffAt (B.open_source.mem_nhds hb)))
  have h : IsLocalHomeomorph f := .mk _ fun x =>
    let ⟨e, hx, heq, _⟩ := charts x; ⟨e, hx, heq⟩
  have distor : ∀ (c : ℝ → M) s t, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c (Icc s t) →
      ENNReal.ofReal (1 - ε) * pathELength 𝓘(ℝ, E) c s t ≤ pathELength 𝓘(ℝ, E) (f ∘ c) s t ∧
      pathELength 𝓘(ℝ, E) (f ∘ c) s t ≤ ENNReal.ofReal (1 + ε) * pathELength 𝓘(ℝ, E) c s t := fun c s t hc => by
    simp only [pathELength_eq_lintegral_mfderiv_Ioo, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    constructor <;> refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_ <;>
      rw [mfderiv_comp_apply u ((hf1 _).mdifferentiableAt one_ne_zero)
        ((hc.contMDiffAt (Icc_mem_nhds hu.1 hu.2)).mdifferentiableAt one_ne_zero), ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (by linarith)] <;>
      apply ENNReal.ofReal_le_ofReal
    exacts [(hdf _ _).1, (hdf _ _).2]
  obtain ⟨H, hH, hradial⟩ := hrad
  have hball : ∀ t ∈ Icc a b, edist (f (γ a)) (f (γ t)) < ENNReal.ofReal r := fun t ht => by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    exact (riemannianEDist_le_pathELength ((hf1.comp_contMDiffOn hγ1).mono (Icc_subset_Icc_right ht.2))
      rfl rfl ht.1).trans_lt ((pathELength_mono le_rfl ht.2).trans_lt hshort)
  -- lift the radial segments starting at γ a
  have lift : ∀ y, edist (f (γ a)) y < ENNReal.ofReal r → ∃ c : ℝ → M, c 0 = γ a ∧
      ContinuousOn c (Icc 0 1) ∧ EqOn (f ∘ c) (H · y) (Icc 0 1) ∧
      ENNReal.ofReal (1 - ε) * edist (γ a) (c 1) ≤ edist (f (γ a)) y := fun y hy => by
    obtain ⟨hx, -, hd, len⟩ := hradial y hy
    have est : ∀ (c : ℝ → M) s t, 0 ≤ s → s ≤ t → t ≤ 1 → ContinuousOn c (Icc s t) →
        EqOn (f ∘ c) (H · y) (Icc s t) →
        ENNReal.ofReal (1 - ε) * edist (c s) (c t) ≤ edist (f (γ a)) y * edist s t := by
      intro c s t hs hst ht hc hl
      have hsc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c (Icc s t) := fun u hu => by
        obtain ⟨e, hm, hfe, hes⟩ := charts (c u)
        rw [show f (c u) = H u y from hl hu] at hes
        have hloc : ∀ᶠ v in 𝓝[Icc s t] u, c v = (e.symm ∘ (H · y)) v := by
          filter_upwards [self_mem_nhdsWithin, hc u hu (e.open_source.mem_nhds hm)] with v hv hv'
          simp [← hl hv, hfe hv', e.left_inv hv']
        exact (hes.comp_contMDiffWithinAt u (hd.mono (Icc_subset_Icc hs ht) u hu)).congr_of_eventuallyEq hloc
          (hloc.self_of_nhdsWithin hu)
      rw [← len s t hs hst ht, IsRiemannianManifold.out (I := 𝓘(ℝ, E)), ← pathELength_congr hl]
      exact (mul_le_mul_right (riemannianEDist_le_pathELength hsc rfl rfl hst) _).trans (distor c s t hsc).1
    obtain ⟨c, hc0, hc, hl⟩ : ∃ c : ℝ → M, c 0 = γ a ∧ ContinuousOn c (Icc 0 1) ∧
        EqOn (f ∘ c) (H · y) (Icc 0 1) := by
      let S : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ c : ℝ → M, c 0 = γ a ∧ ContinuousOn c (Icc 0 t) ∧
        EqOn (f ∘ c) (H · y) (Icc 0 t)}
      have hz : 0 ∈ S := ⟨left_mem_Icc.mpr zero_le_one, fun _ => γ a, rfl, continuousOn_const, by simp [hx]⟩
      have hb : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
      have hne : S.Nonempty := ⟨0, hz⟩
      have hm0 : 0 ≤ sSup S := le_csSup hb hz
      have hm1 : sSup S ≤ 1 := csSup_le hne fun _ ht => ht.1.2
      choose c hc using fun t : S => t.2.2
      have proj (t : S) : f (c t t) = H t y := (hc t).2.2 (right_mem_Icc.mpr t.2.1.1)
      have cmp (s t : S) (hst : s ≤ t) :
          ENNReal.ofReal (1 - ε) * edist (c s s) (c t t) ≤ edist (f (γ a)) y * edist s t := by
        have h0 := s.2.1.1
        have incl : Icc (0 : ℝ) s ⊆ Icc 0 t.1 := Icc_subset_Icc_right hst
        rw [(T2Space.isSeparatedMap f).eqOn_of_comp_eqOn h.isLocallyInjective isPreconnected_Icc (hc s).2.1
          ((hc t).2.1.mono incl) ((hc s).2.2.trans ((hc t).2.2.mono incl).symm) (left_mem_Icc.mpr h0)
          ((hc s).1.trans (hc t).1.symm) (right_mem_Icc.mpr h0)]
        exact est (c t) s t h0 hst t.2.1.2 ((hc t).2.1.mono (Icc_subset_Icc_left h0))
          ((hc t).2.2.mono (Icc_subset_Icc_left h0))
      have hg : LipschitzWith ((ENNReal.ofReal (1 - ε))⁻¹ * edist (f (γ a)) y).toNNReal fun t : S => c t t := by
        intro s t
        rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hk) hy.ne_top), mul_assoc,
          ← ENNReal.mul_le_iff_le_inv hk ENNReal.ofReal_ne_top]
        rcases le_total s t with hst | hst
        · exact cmp s t hst
        · rw [edist_comm, edist_comm s]
          exact cmp t s hst
      have := mem_closure_iff_comap_neBot.mp ((isLUB_csSup hne hb).mem_closure hne)
      obtain ⟨z, hz⟩ := CompleteSpace.complete ((cauchy_nhds.comap' le_rfl this).map hg.uniformContinuous)
      have hS : Tendsto ((↑) : S → ℝ) (comap (↑) (𝓝 (sSup S))) (𝓝[Icc 0 1] sSup S) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, .of_forall fun t => t.2.1⟩
      have hdm := hd.continuousOn _ ⟨hm0, hm1⟩
      have hzm : f z = H (sSup S) y := tendsto_nhds_unique ((h.continuous.tendsto z).comp hz)
        ((hdm.tendsto.comp hS).congr fun t => (proj t).symm)
      -- extend a nearly maximal lift with the local inverse at the limit point
      let e := h.localInverseAt z
      have hzs : H (sSup S) y ∈ e.source := hzm ▸ h.apply_self_mem_localInverseAt_source
      obtain ⟨δ, hδ, hδe⟩ := Metric.mem_nhdsWithin_iff.mp
        (hdm.preimage_mem_nhdsWithin (e.open_source.mem_nhds hzs))
      obtain ⟨s, hs, hs'⟩ := ((tendsto_comap.eventually (lt_mem_nhds (sub_lt_self _ hδ))).and
        (Tendsto.eventually hz (e.open_target.mem_nhds h.self_mem_localInverseAt_target))).exists
      let t := min 1 (sSup S + δ / 2)
      have ht1 : t ≤ 1 := min_le_left _ _
      have hst : (s : ℝ) ≤ t := (le_csSup hb s.2).trans (le_min hm1 (by linarith))
      have h0 := s.2.1.1
      have hmaps : MapsTo (H · y) (Icc s t) e.source := fun u hu => by
        refine hδe ⟨?_, h0.trans hu.1, hu.2.trans ht1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := hu.2.trans (min_le_right _ _)
        constructor <;> linarith [hu.1]
      have hglue : c s s = e (H s y) :=
        h.injOn_localInverseAt_target hs' (e.map_source (hmaps (left_mem_Icc.mpr hst)))
          ((proj s).trans (h.apply_localInverseAt_of_mem (hmaps (left_mem_Icc.mpr hst))).symm)
      have htS : t ∈ S := by
        let u := fun v : ℝ => if v ≤ s then c s v else e (H v y)
        have hu : EqOn u (c s) (Icc 0 s) := fun _ hv => if_pos hv.2
        have hv : EqOn u (fun v => e (H v y)) (Icc s t) := fun v hv => by
          rcases hv.1.eq_or_lt with rfl | hlt
          · simpa [u] using hglue
          · exact if_neg hlt.not_ge
        refine ⟨⟨h0.trans hst, ht1⟩, u, (hu (left_mem_Icc.mpr h0)).trans (hc s).1, ?_⟩
        rw [← Icc_union_Icc_eq_Icc h0 hst]
        exact ⟨((hc s).2.1.congr hu).union_of_isClosed
            ((e.continuousOn.comp (hd.continuousOn.mono (Icc_subset_Icc h0 ht1)) hmaps).congr hv)
            isClosed_Icc isClosed_Icc,
          ((hu.comp_left (g := f)).trans (hc s).2.2).union
            ((hv.comp_left (g := f)).trans fun _ hv => h.apply_localInverseAt_of_mem (hmaps hv))⟩
      have := (min_le_iff.mp (le_csSup hb htS)).resolve_right (by linarith)
      rw [show t = 1 from min_eq_left (by linarith)] at htS
      exact htS.2
    refine ⟨c, hc0, hc, hl, ?_⟩
    simpa [hc0, edist_dist] using est c 0 1 le_rfl zero_le_one le_rfl hc hl
  choose c hc0 hc hl bound using fun t : Icc a b => lift _ (hball t t.2)
  have hγc : Continuous fun t : Icc a b => γ t := hγ.continuousOn.domRestrict
  have hG : Continuous fun z : unitInterval × Icc a b => c z.2 z.1 :=
    h.continuous_lift (T2Space.isSeparatedMap f)
      ⟨fun z : unitInterval × Icc a b => H z.1 (f (γ z.2)), hH.comp_continuous
        (continuous_fst.prodMk (h.continuous.comp (hγc.comp continuous_snd))) fun z => ⟨trivial, hball _ z.2.2⟩⟩
      (funext fun z => hl z.2 z.1.2) (continuous_const.congr fun t => (hc0 t).symm) fun t => (hc t).domRestrict
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := a) (b := b))
  have heq : (fun t : Icc a b => c t 1) = fun t : Icc a b => γ t :=
    (T2Space.isSeparatedMap f).eq_of_comp_eq h.isLocallyInjective (hG.comp (.prodMk_right 1)) hγc
      (funext fun t => (hl t (right_mem_Icc.mpr zero_le_one)).trans (hradial _ (hball t t.2)).2.1)
      ⟨a, left_mem_Icc.mpr hab.le⟩ (ends _ _ ((bound _).trans_eq (edist_self _))).symm
  have hcomp : ENNReal.ofReal (1 - ε) * edist (γ a) (γ b) ≤ edist (f (γ a)) (f (γ b)) := by
    let t : Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
    have hb := bound t
    rwa [show c t 1 = γ b from congr_fun heq t] at hb
  have hfeq : f (γ a) = f (γ b) ↔ γ a = γ b :=
    ⟨fun h => ends _ _ (by simpa [h] using hcomp), congrArg f⟩
  refine ⟨hcomp, hfeq, fun hmin => ⟨?_, fun hpos => ?_⟩⟩
  · have hu := (distor γ a b hγ1).2
    rw [hmin] at hu
    exact (mul_le_mul_right hu _).trans ((mul_left_comm _ _ _).trans_le (mul_le_mul_right hcomp _))
  · refine ⟨(ENNReal.mul_pos hk hpos.ne').trans_le (distor γ a b hγ1).1, fun hloop => ?_⟩
    simp [hmin, hfeq.mp hloop] at hpos
