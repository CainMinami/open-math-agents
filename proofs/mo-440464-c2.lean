import OMAStatements.S_mo_440464_c2

open OMA.S_mo_440464_c2 Matrix

private lemma axis_unit (j : I3) : ‖axis j‖ = 1 := by
  have e : axis j = EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [axis, eq_comm]
  rw [e, PiLp.norm_single, norm_one]

private lemma split_unit (x : V) :
    ∃ u : V, ‖u‖ = 1 ∧ x = ‖x‖ • u := by
  by_cases h : x = 0
  · exact ⟨axis 0, axis_unit _, by simp [h]⟩
  exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)],
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x).symm⟩

private lemma ray_iff (A : M) (x y : V) : ray (globe A) x y ↔ act A x = y := by
  constructor
  · rintro ⟨u,v,⟨_,hv⟩,r,_,rfl,rfl⟩
    exact (map_smul (act A) r u).trans (congrArg (r • ·) hv.symm)
  · intro h
    obtain ⟨u,hu,e⟩ := split_unit x
    exact ⟨u,act A u,⟨hu,rfl⟩,‖x‖,norm_nonneg _,e,
      h.symm.trans ((congrArg (act A) e).trans (map_smul _ _ _))⟩

private lemma pair_iff (A : M) (z w : C) :
    paired (globe A) z w ↔ complexify A *ᵥ z = w := by
  have er : act A (reV z) = reV (complexify A *ᵥ z) := by
    ext i
    simp [act, Matrix.toLpLin_apply, reV, complexify, mulVec, dotProduct, Complex.re_sum]
  have ei : act A (imV z) = imV (complexify A *ᵥ z) := by
    ext i
    simp [act, Matrix.toLpLin_apply, imV, complexify, mulVec, dotProduct, Complex.im_sum]
  rw [paired, ray_iff, ray_iff, er, ei]
  constructor
  · rintro ⟨hr,hi⟩
    funext i
    exact Complex.ext (congrArg (fun x : V => x i) hr) (congrArg (fun x : V => x i) hi)
  · intro h
    rw [h]
    exact ⟨rfl,rfl⟩

private lemma stretch (A : M) : gains A = lengths (globe A) := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,hu,e⟩ := split_unit x
    refine ⟨u,act A u,⟨hu,rfl⟩,?_⟩
    have he := congrArg (act A) e
    rw [he, map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      mul_comm, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx)]
  · rintro ⟨u,v,⟨hu,hv⟩,rfl⟩
    change ‖u‖ = 1 at hu
    change v = act A u at hv
    exact ⟨u, norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero), by rw [hv, hu, div_one]⟩

private lemma extremes (A : M) :
    ∃ lo hi : ℝ, IsLeast (lengths (globe A)) lo ∧
      IsGreatest (lengths (globe A)) hi ∧
      condition A = if lo = 0 then ⊤ else ENNReal.ofReal (hi / lo) := by
  have ne : (Metric.sphere (0 : V) 1).Nonempty :=
    ⟨axis 0, by simpa using axis_unit 0⟩
  have hc : Continuous (fun x : V => ‖act A x‖) :=
    (act A).continuous_of_finiteDimensional.norm
  obtain ⟨u,hu,lu⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn ne hc.continuousOn
  obtain ⟨v,hv,gv⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn ne hc.continuousOn
  have hl : IsLeast (lengths (globe A)) ‖act A u‖ := by
    refine ⟨⟨u,act A u,⟨by simpa using hu,rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨x,y,⟨hx,hy⟩,rfl⟩
    change y = act A x at hy
    subst y
    exact lu (by simpa using hx : x ∈ Metric.sphere (0 : V) 1)
  have hg : IsGreatest (lengths (globe A)) ‖act A v‖ := by
    refine ⟨⟨v,act A v,⟨by simpa using hv,rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨x,y,⟨hx,hy⟩,rfl⟩
    change y = act A x at hy
    subst y
    exact gv (by simpa using hx : x ∈ Metric.sphere (0 : V) 1)
  refine ⟨_,_,hl,hg,?_⟩
  have hz : 0 ∈ lengths (globe A) ↔ ‖act A u‖ = 0 :=
    ⟨fun h => le_antisymm (hl.2 h) (norm_nonneg _), fun h => h ▸ hl.1⟩
  simp only [condition, stretch, hz, hl.csInf_eq, hg.csSup_eq]

private lemma jordan_read (A : M) (d : I3 → ℂ) (b c : Bool) :
    chains (globe A) d b c ↔
      ∃ P : CM, P.det ≠ 0 ∧ complexify A * P = P * jordan d b c := by
  simp only [chains, pair_iff]
  apply exists_congr
  intro P
  apply and_congr_right
  intro _
  have h0 : (P * jordan d b c).col 0 = d 0 • P.col 0 := by
    funext i
    simp [Matrix.col, Matrix.mul_apply, jordan, Fin.sum_univ_succ]
    exact mul_comm _ _
  have h1 : (P * jordan d b c).col 1 =
      d 1 • P.col 1 + if b then P.col 0 else 0 := by
    funext i
    cases b <;> simp [Matrix.col, Matrix.mul_apply, jordan, Fin.sum_univ_succ,
      add_comm] <;> exact mul_comm _ _
  have h2 : (P * jordan d b c).col 2 =
      d 2 • P.col 2 + if c then P.col 1 else 0 := by
    funext i
    cases c <;> simp [Matrix.col, Matrix.mul_apply, jordan, Fin.sum_univ_succ,
      add_comm] <;> exact mul_comm _ _
  rw [← h0, ← h1, ← h2]
  change ((complexify A * P).col 0 = _ ∧ (complexify A * P).col 1 = _ ∧
    (complexify A * P).col 2 = _) ↔ _
  constructor
  · rintro ⟨e,f,g⟩
    apply Matrix.ext_col
    intro j
    fin_cases j
    · exact e
    · exact f
    · exact g
  · intro h
    rw [h]
    exact ⟨rfl,rfl,rfl⟩

private lemma proj_read (A : M) (i j : I3) (t : ℝ) :
    projection (globe A) i j t ↔ A i j = t := by
  have h : act A (axis j) i = A i j := by
    change (A *ᵥ Pi.single j 1) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  change (∃ v : V, (‖axis j‖ = 1 ∧ v = act A (axis j)) ∧ v i = t) ↔ _
  simp [axis_unit, h]

theorem OMA.solution : type_of% @OMA.S_mo_440464_c2.main := by
  intro A
  refine ⟨?_,fun t z _ => pair_iff A z _, fun d b c _ _ => jordan_read A d b c,
    extremes A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t hx
    constructor
    · rintro ⟨u,hu,e⟩
      have f : act A u = t • u := hu.2.symm
      rw [e, map_smul, f, smul_comm]
    · intro h
      obtain ⟨u,hu,e⟩ := split_unit x
      refine ⟨u,⟨hu,?_⟩,e⟩
      change t • u = act A u
      have he : ‖x‖ • (t • u) = ‖x‖ • act A u := by
        rw [smul_comm, ← map_smul, ← e, h]
      have hn := norm_ne_zero_iff.mpr hx
      simpa only [inv_smul_smul₀ hn] using congrArg (fun v : V => ‖x‖⁻¹ • v) he
  · intro B Q
    constructor
    · intro h x
      obtain ⟨u,hu,e⟩ := split_unit (Q.symm x)
      have f : Q (act A u) = act B (Q u) := ((h u _).mp ⟨hu,rfl⟩).2
      have g := congrArg Q e
      rw [Q.apply_symm_apply, map_smul] at g
      rw [e, map_smul, map_smul, f]
      exact (congrArg (act B) g).trans (map_smul _ _ _)
    · intro h x y
      change (‖x‖ = 1 ∧ y = act A x) ↔ (‖Q x‖ = 1 ∧ Q y = act B (Q x))
      simp [h]
  · constructor
    · intro h
      ext t
      constructor
      · rintro ⟨u,v,⟨hu,hv⟩,rfl⟩
        change v = act A u at hv
        subst v
        exact (h u).trans hu
      · intro ht
        rw [Set.mem_singleton_iff] at ht
        subst t
        exact ⟨axis 0,_,⟨axis_unit _,rfl⟩,(h _).trans (axis_unit _)⟩
    · intro h x
      obtain ⟨u,hu,e⟩ := split_unit x
      have a : ‖act A u‖ ∈ lengths (globe A) := ⟨u,_,⟨hu,rfl⟩,rfl⟩
      rw [h, Set.mem_singleton_iff] at a
      conv => lhs; rw [e,map_smul,norm_smul,a, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  · simp only [IsDiag, Pairwise, proj_read]
  · simp only [BlockTriangular, id_eq, proj_read]
  · simp only [BlockTriangular, id_eq, proj_read, transpose_apply]
    exact ⟨fun h i j => @h j i, fun h i j => h j i⟩
  · simp only [proj_read]
    constructor
    · intro h i j t
      have e : A j i = A i j := congrArg (fun X : M => X i j) h
      rw [e]
    · intro h
      exact Matrix.ext fun i j => (h i j _).mp rfl
