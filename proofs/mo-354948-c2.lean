import OMAStatements.S_mo_354948_c2

open MeasureTheory Filter Set OMA.S_mo_354948_c2
open scoped ContDiff Topology

-- Restore strict positivity on the plateau, where the derivative vanishes.
private lemma weight (b : Plane → ℝ) (hb : Continuous b) :
    ∃ a : Plane → ℝ, (∀ z, 0 < a z) ∧ MemLp a 2 volume ∧
      ∀ z, b z ≠ 1 → a z ≤ (1 - b z)^2 := by
  let w : Plane → ℝ := fun z => √((1 + ‖z‖) ^ (-(3 : ℝ)))
  have hw : ∀ z, 0 < w z := by intro z; unfold w; positivity
  have wm : Measurable w := by unfold w; fun_prop
  have wl : MemLp w 2 volume := by
    apply (memLp_two_iff_integrable_sq wm.aestronglyMeasurable).mpr
    have h : (Module.finrank ℝ Plane : ℝ) < 3 := by
      norm_num [Plane, Module.finrank_prod]
    have hs : (fun z => w z ^ 2) = fun z : Plane => (1 + ‖z‖) ^ (-(3 : ℝ)) := by
      funext z
      exact Real.sq_sqrt (by positivity)
    rw [hs]
    exact integrable_one_add_norm h
  let a : Plane → ℝ := fun z => if b z = 1 then w z else min (w z) ((1 - b z)^2)
  have ha : ∀ z, 0 < a z := by
    intro z
    dsimp [a]
    split
    · exact hw z
    · rename_i h
      exact lt_min (hw z) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h)))
  refine ⟨a, ha, wl.mono ?_ (Eventually.of_forall fun z => ?_), ?_⟩
  · apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_eq_fun hb.measurable measurable_const) wm
      (wm.min ((measurable_const.sub hb.measurable).pow_const 2))
  · rw [Real.norm_of_nonneg (ha z).le, Real.norm_of_nonneg (hw z).le]
    dsimp [a]
    split
    · exact le_rfl
    · exact min_le_left _ _
  · intro z hz
    simp only [a, if_neg hz]
    exact min_le_right _ _

private lemma testDeriv (b : Plane → ℝ) (hb : ContDiff ℝ ∞ b)
    (e : ℝ) (he : 0 < e) (z : Plane) (hz : b z ≤ 1) :
    fderiv ℝ (fun y => e * b y / (e + (1 - b y))) z =
      (e * (1 + e) / (e + (1 - b z))^2) • fderiv ℝ b z := by
  have h : HasDerivAt (fun x : ℝ => e * x / (e + (1 - x)))
      (e * (1 + e) / (e + (1 - b z))^2) (b z) := by
    have hi := hasDerivAt_id' (b z)
    rw [show e * (1 + e) = e * 1 * (e + (1 - b z)) - e * b z * (-1) by ring]
    exact (hi.const_mul e).fun_div ((hi.const_sub 1).const_add e)
      (by dsimp; linarith)
  exact (h.comp_hasFDerivAt z ((hb.differentiable (by simp)) z).hasFDerivAt).fderiv

private lemma cutoffs :
    ∃ b F : Plane → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ Domain ∧
      (∀ z, b z ≤ 1) ∧ Continuous F ∧ HasCompactSupport F ∧ tsupport F ⊆ Domain ∧
      (0 < ∫ z in Domain, F z) ∧ ∀ z, F z ≠ 0 → b z = 1 := by
  let p : Plane := (1, 0)
  have hp : Domain ∈ 𝓝 p :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds (by norm_num [p, Domain])
  obtain ⟨f, hs, hc, hd, _, hf⟩ := exists_contDiff_tsupport_subset (n := ⊤) hp
  let b := fun z => Real.smoothTransition (2 * f z)
  let F := fun z => Real.smoothTransition (2 * f z - 1)
  have bs : Function.support b ⊆ Function.support f := by
    intro z hz h
    apply hz
    exact Real.smoothTransition.zero_of_nonpos (by rw [h]; norm_num)
  have fs : Function.support F ⊆ Function.support f := by
    intro z hz h
    apply hz
    exact Real.smoothTransition.zero_of_nonpos (by rw [h]; norm_num)
  have bd : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hd)
  have fc : Continuous F :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous.comp
      ((continuous_const.mul hd.continuous).sub continuous_const)
  have ft : tsupport F ⊆ Domain := (closure_mono fs).trans hs
  refine ⟨b, F, bd, hc.mono bs, (closure_mono bs).trans hs,
    fun _ => Real.smoothTransition.le_one _, fc, hc.mono fs, ft, ?_, ?_⟩
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      Classical.byContradiction fun hn => hz (ft (subset_closure (show z ∈ Function.support F from hn))))]
    apply integral_pos_of_integrable_nonneg_nonzero (x := p) fc
      (fc.integrable_of_hasCompactSupport (hc.mono fs))
      (fun _ => Real.smoothTransition.nonneg _)
    unfold F
    rw [Real.smoothTransition.one_of_one_le (by rw [hf]; norm_num)]
    exact one_ne_zero
  · intro z hz
    apply Real.smoothTransition.one_of_one_le
    by_contra! h
    exact hz (Real.smoothTransition.zero_of_nonpos (by linarith))

private lemma derivLp (b : Plane → ℝ) (hd : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport b) (v : Plane) :
    MemLp (fun z => fderiv ℝ b z v) 2 (volume.restrict Domain) := by
  apply Continuous.memLp_of_hasCompactSupport
  · exact (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  · apply (hc.fderiv ℝ).mono
    intro z hz h
    apply hz
    change fderiv ℝ b z v = 0
    rw [h]
    rfl

private lemma smallParam (I M : ℝ) (h : 0 < I) :
    ∃ e : ℝ, 0 < e ∧ e * (1 + e) * M < I := by
  have hc : Continuous (fun e : ℝ => e * (1 + e) * M) := by fun_prop
  have ht : ∀ᶠ e in 𝓝[>] (0 : ℝ), e * (1 + e) * M < I :=
    (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (by simpa using h))
  have hp : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  exact (hp.and ht).exists

theorem OMA.solution : type_of% @OMA.S_mo_354948_c2.main := by
  let μ : Measure Plane := volume.restrict Domain
  obtain ⟨b, F, bd, bc, bs, br, fc, fk, fs, fp, plateau⟩ := cutoffs
  obtain ⟨a, ap, al, ab⟩ := weight b bd.continuous
  refine ⟨a, F, ap, al.restrict Domain, fc.memLp_of_hasCompactSupport fk, fk, fs, ?_⟩
  rintro ⟨ut, ux, ht, hx, weak⟩
  let W := fun z => -ut z * fderiv ℝ b z (1,0) + ux z * fderiv ℝ b z (0,1)
  have wi : Integrable W μ :=
    (ht.neg.integrable_mul (derivLp b bd bc (1,0))).add
      (hx.integrable_mul (derivLp b bd bc (0,1)))
  obtain ⟨e, he, small⟩ := smallParam _ (∫ z, |W z| ∂μ) fp
  -- This test equals one on the forcing support. Its derivative away from
  -- the plateau is controlled after multiplication by the weight.
  let φ := fun z => e * b z / (e + (1 - b z))
  have den (z : Plane) : 0 < e + (1 - b z) := by linarith [br z]
  have pd : ContDiff ℝ ∞ φ :=
    (contDiff_const.mul bd).div (contDiff_const.add (contDiff_const.sub bd))
      (fun z => (den z).ne')
  have ps : Function.support φ ⊆ Function.support b := by
    intro z hz h
    apply hz
    simp [φ, h]
  have eqn := weak φ pd (bc.mono ps) ((closure_mono ps).trans bs)
  let C := e * (1 + e)
  have cp : 0 < C := by unfold C; positivity
  let G := fun z => a z * (C / (e + (1 - b z))^2) * W z
  have bound : ∀ z, ‖G z‖ ≤ C * |W z| := by
    intro z
    by_cases h : b z = 1
    · have hm : IsLocalMax b z := Eventually.of_forall fun y => h.symm ▸ br y
      have hw : W z = 0 := by simp [W, hm.fderiv_eq_zero]
      simp [G, hw]
    · have ha := ap z
      have hc : a z * (C / (e + (1 - b z))^2) ≤ C := by
        rw [← mul_div_assoc, div_le_iff₀ (pow_pos (den z) 2), mul_comm (a z)]
        apply mul_le_mul_of_nonneg_left _ cp.le
        exact (ab z h).trans (pow_le_pow_left₀ (sub_nonneg.mpr (br z)) (by linarith) 2)
      unfold G
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ a z * (C / (e + (1 - b z))^2) by positivity)]
      exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have major := wi.abs.const_mul C
  have gi : Integrable G μ := by
    apply major.mono' _ (Eventually.of_forall bound)
    have cm : Measurable (fun z => C / (e + (1 - b z))^2) := by
      have := bd.continuous
      fun_prop
    exact ((al.restrict Domain).aestronglyMeasurable.mul cm.aestronglyMeasurable).mul
      wi.aestronglyMeasurable
  have zero : (∫ z, G z + F z ∂μ) = 0 := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) eqn
    have hF : F z * φ z = F z := by
      by_cases h : F z = 0
      · simp [h]
      · simp [φ, plateau z h, he.ne']
    rw [hF]
    unfold φ
    rw [testDeriv b bd e he z (br z)]
    simp only [smul_apply, smul_eq_mul, G, C, W]
    ring
  rw [integral_add gi (fc.integrable_of_hasCompactSupport fk)] at zero
  have le := (norm_integral_le_integral_norm G (μ := μ)).trans
    (integral_mono gi.norm major bound)
  rw [integral_const_mul, Real.norm_eq_abs] at le
  change C * (∫ z, |W z| ∂μ) < ∫ z, F z ∂μ at small
  linarith [neg_le_abs (∫ z, G z ∂μ)]
