import OMAStatements.S_mo_455971_c2

open OMA.S_mo_455971_c2 MeasureTheory Set Metric Filter Topology
open scoped Pointwise
noncomputable section

private abbrev Config := Fin 8 → TwoSphere
private abbrev Ray := Ioi (0 : ℝ)
private abbrev ν := Measure.volumeIoiPow 2

private lemma mass : σ.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp [Space, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

private lemma null_point (p : TwoSphere) : σ {p} = 0 := by
  have hp : p.val ≠ 0 := by intro h; simpa [h] using p.property
  have hn : Submodule.span ℝ {p.val} ≠ ⊤ := by
    intro h
    have he := finrank_span_singleton (K := ℝ) hp
    rw [h] at he
    simp [Space] at he
  rw [Measure.toSphere_apply' _ (measurableSet_singleton p), image_singleton]
  suffices volume (Ioo (0 : ℝ) 1 • ({p.val} : Set Space)) = 0 by rw [this, mul_zero]
  apply measure_mono_null _ (Measure.addHaar_submodule volume _ hn)
  rintro _ ⟨a, _, x, hx, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

private lemma dist_bound (x y : TwoSphere) : dist x y ≤ 2 := by
  change dist x.val y.val ≤ 2
  simpa [dist_comm (0 : Space) y.val, mem_sphere.mp x.property, mem_sphere.mp y.property,
    one_add_one_eq_two] using dist_triangle x.val 0 y.val

/- 三维球内的 |y|⁻² 可积。平移后沿射线积分，用它控制球面上的单极点。 -/
private def kernel (y : Space) : ℝ :=
  (ball (0 : Space) 5).indicator (fun z => (‖z‖ ^ 2)⁻¹) y

private lemma kernel_int : Integrable kernel := by
  unfold kernel
  rw [integrable_indicator_iff measurableSet_ball]
  apply (integrableOn_fun_norm_addHaar volume (f := fun t => (t ^ 2)⁻¹)).mpr
  apply (integrableOn_const (C := (1 : ℝ)) (by simp)).congr_fun_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp [Space, smul_eq_mul, ht.1.ne']

private def polar (p : TwoSphere) (z : TwoSphere × Ray) : ℝ :=
  kernel (z.2.val • z.1.val - p.val)

private lemma polar_int (p : TwoSphere) : Integrable (polar p) (σ.prod ν) := by
  have h := (measurePreserving_sub_right volume p.val).integrable_comp_of_integrable kernel_int
  have h' := (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : Space)).compl).mp
    (h.integrableOn (s := {0}ᶜ))
  let e := homeomorphUnitSphereProd Space
  have hmp := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have hi := (hmp.integrable_comp_emb e.measurableEmbedding
    (g := (kernel ∘ (fun y : Space => y - p.val)) ∘ Subtype.val ∘ e.symm)).mp
      (by simpa only [Function.comp_assoc, Homeomorph.symm_comp_self, Function.comp_id, e] using h')
  unfold polar
  simpa [e, Function.comp_def, Space, ν, σ] using hi

private lemma ray_bound (x p : TwoSphere) (hx : x ≠ p)
    (hi : Integrable (fun r => polar p (x,r)) ν) :
    (dist x p)⁻¹ ≤ 4 * ∫ r, polar p (x,r) ∂ν := by
  let d := dist x p
  have hd : 0 < d := dist_pos.mpr hx
  let a : Ray := ⟨1, mem_Ioi.mpr one_pos⟩
  let b : Ray := ⟨1 + d, by change 0 < 1 + d; positivity⟩
  let R := Iio b \ Iio a
  have hf : ν (Iio b) ≠ ⊤ := by simp [ν, Measure.volumeIoiPow_apply_Iio]
  have hR : ν R ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hf
  have hm : d ≤ ν.real R := by
    have hab : a ≤ b := by change (1 : ℝ) ≤ 1 + d; linarith
    rw [measureReal_sdiff (Iio_subset_Iio hab) measurableSet_Iio hf]
    simp only [measureReal_def, ν, Measure.volumeIoiPow_apply_Iio, a, b]
    norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + d) ^ 3 / 3)]
    nlinarith [pow_pos hd 3, sq_nonneg d]
  have hl : ∀ r ∈ R, ((2*d)^2)⁻¹ ≤ polar p (x,r) := by
    intro r hr
    have h1 : 1 ≤ r.val := le_of_not_gt hr.2
    have h2 : r.val < 1 + d := hr.1
    have hn : ‖r.val • x.val - p.val‖ < 2*d := by
      have ht := dist_triangle (r.val • x.val) x.val p.val
      simp only [dist_eq_norm] at ht
      rw [show r.val • x.val - x.val = (r.val - 1) • x.val by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr h1), show ‖x.val‖ = 1 by simp, mul_one] at ht
      have he : ‖x.val - p.val‖ = d := (dist_eq_norm _ _).symm
      linarith
    have hb : r.val • x.val - p.val ∈ ball (0 : Space) 5 := by
      rw [mem_ball, dist_zero_right]
      have : d ≤ 2 := dist_bound x p
      linarith
    simp only [polar, kernel, indicator_of_mem hb]
    have hne : r.val • x.val - p.val ≠ 0 := by
      intro h
      have he := congrArg norm (sub_eq_zero.mp h)
      have hr1 : 0 < r.val := r.property
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr1] at he
      exact hx (Subtype.ext (by simpa [he] using sub_eq_zero.mp h))
    exact inv_anti₀ (by positivity) (by gcongr)
  have hp : 0 ≤ᵐ[ν] fun r => polar p (x,r) := by
    filter_upwards with r
    unfold polar kernel
    exact indicator_nonneg (fun _ _ => by positivity) _
  have hlow := (setIntegral_ge_of_const_le (measurableSet_Iio.diff measurableSet_Iio) hR hl
    hi.integrableOn).trans (setIntegral_le_integral hi hp)
  rw [smul_eq_mul] at hlow
  change d⁻¹ ≤ _
  calc
    d⁻¹ = 4 * (d * ((2*d)^2)⁻¹) := by field_simp; ring
    _ ≤ 4 * (ν.real R * ((2*d)^2)⁻¹) := by gcongr
    _ ≤ _ := by gcongr

private lemma inv_dist_int (p : TwoSphere) :
    Integrable (fun x => (dist x p)⁻¹) σ := by
  have h := polar_int p
  refine (h.integral_prod_left.const_mul 4).mono' (by fun_prop) ?_
  filter_upwards [h.prod_right_ae, show ∀ᵐ x ∂σ, x ≠ p from
    (ae_iff.mpr (by simpa using null_point p))] with x hi hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact ray_bound x p hx hi

private lemma profile_cont (p : Config) : Continuous (profile p) := by
  unfold profile
  exact continuous_finsetProd _ fun i _ => by fun_prop

private lemma profile_nonneg (p : Config) (x : TwoSphere) : 0 ≤ profile p x :=
  Finset.prod_nonneg fun _ _ => by positivity

private lemma profile_le (p : Config) (x : TwoSphere) : profile p x ≤ 1 := by
  apply Finset.prod_le_one (fun _ _ => by positivity)
  intro i _
  exact (div_le_one (by norm_num : (0:ℝ) < 2)).mpr (dist_bound x (p i))

private lemma profile_ae (p : Config) : ∀ᵐ x ∂σ, 0 < profile p x := by
  have h : ∀ᵐ x ∂σ, ∀ i, x ≠ p i :=
    ae_all_iff.mpr fun i => ae_iff.mpr (by simpa using null_point (p i))
  filter_upwards [h] with x hx
  exact Finset.prod_pos fun i _ => div_pos (dist_pos.mpr (hx i)) (by norm_num)

/- 每点附近至多一个因子有极点。将其余因子限制到紧邻域。 -/
private lemma inv_profile_int (p : Config) (hp : Function.Injective p) :
    Integrable (fun x => (profile p x)⁻¹) σ := by
  apply integrableOn_univ.mp
  apply LocallyIntegrable.integrableOn_isCompact _ isCompact_univ
  intro y
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≠ i → y ≠ p j := by
    by_cases h : ∃ i, y = p i
    · obtain ⟨i, rfl⟩ := h
      exact ⟨i, fun j hj he => hj (hp he.symm)⟩
    · exact ⟨0, fun j _ he => h ⟨j, he⟩⟩
  let g : TwoSphere → ℝ := fun x => ∏ j ∈ Finset.univ.erase i, dist x (p j) / 2
  have hg : Continuous g := continuous_finsetProd _ fun _ _ => by fun_prop
  have hy : 0 < g y := Finset.prod_pos fun j hj =>
    div_pos (dist_pos.mpr (hi j (Finset.mem_erase.mp hj).1)) (by norm_num)
  obtain ⟨K, hK, hky, hsub⟩ := exists_compact_subset (isOpen_lt continuous_const hg) hy
  refine ⟨K, mem_interior_iff_mem_nhds.mp hky, ?_⟩
  have hgi : ContinuousOn (fun x => (g x)⁻¹) K :=
    hg.continuousOn.inv₀ fun x hx => ne_of_gt (hsub hx)
  apply (((inv_dist_int (p i)).const_mul 2).integrableOn.mul_continuousOn hgi hK).congr_fun
    _ hK.measurableSet
  intro x _
  dsimp only [profile]
  rw [← Finset.mul_prod_erase _ (fun j => dist x (p j) / 2) (Finset.mem_univ i)]
  simp [g, div_eq_mul_inv, mul_comm, mul_assoc]

private def firstMoment (p : Config) := ∫ x, profile p x ∂σ

private def spread (p : Config) :=
  ∫ x, (σ.real univ * profile p x - firstMoment p)^2 ∂σ

private lemma full_mass_pos : 0 < σ.real univ := by
  rw [mass]
  positivity

private lemma moment_pos (p : Config) : 0 < firstMoment p := by
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  obtain ⟨x, hx⟩ := (profile_ae p).exists
  exact integral_pos_of_integrable_nonneg_nonzero (profile_cont p)
    ((profile_cont p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (profile_nonneg p) hx.ne'

private lemma spread_pos (p : Config) : 0 < spread p := by
  have h : Continuous fun x => (σ.real univ * profile p x - firstMoment p)^2 :=
    (continuous_const.mul (profile_cont p) |>.sub continuous_const).pow 2
  have hz : profile p (p 0) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
  exact integral_pos_of_integrable_nonneg_nonzero (x := p 0) h
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => sq_nonneg _) (by simp [hz, (moment_pos p).ne'])

private lemma spread_cont : Continuous spread := by
  have h : Continuous (Function.uncurry profile) := by
    unfold Function.uncurry profile
    exact continuous_finsetProd _ fun i _ => by fun_prop
  have hi : Continuous firstMoment := by
    unfold firstMoment
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := σ) h isCompact_univ)
  let F := fun (p : Config) (x : TwoSphere) =>
    (σ.real univ * profile p x - firstMoment p)^2
  have hf : Continuous (Function.uncurry F) :=
    ((continuous_const.mul h).sub (hi.comp continuous_fst)).pow 2
  unfold spread
  simpa only [setIntegral_univ, F] using
    (continuous_parametric_integral_of_continuous (μ := σ) hf isCompact_univ)


private def inverseMoment (p : Config) := ∫ x, (profile p x)⁻¹ ∂σ

/- 在 0 < f ≤ 1 处，把平方偏差除以 f 只会增大它。
   积分后得到原曲率比与 1 之差的定量下界。 -/
private lemma spread_bound (p : Config) (hp : Function.Injective p) :
    spread p ≤ firstMoment p * (firstMoment p * inverseMoment p - σ.real univ ^ 2) := by
  let S := σ.real univ
  let m := firstMoment p
  have hf := (profile_cont p).integrable_of_hasCompactSupport
    (μ := σ) (HasCompactSupport.of_compactSpace _)
  have hc : Continuous fun x => (S * profile p x - m)^2 :=
    ((continuous_const.mul (profile_cont p)).sub continuous_const).pow 2
  have h₁ := hf.const_mul (S^2)
  have h₂ : Integrable (fun _ : TwoSphere => 2 * S * m) σ := integrable_const _
  have h₃ := (inv_profile_int p hp).const_mul (m^2)
  have h₄ : Integrable (fun x => S^2 * profile p x - 2*S*m) σ := h₁.sub h₂
  have h₅ : Integrable (fun x => (S^2 * profile p x - 2*S*m) + m^2 * (profile p x)⁻¹) σ :=
    h₄.add h₃
  calc
    spread p ≤ ∫ x, (S^2 * profile p x - 2*S*m) + m^2 * (profile p x)⁻¹ ∂σ := by
      apply integral_mono_ae
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        h₅
      filter_upwards [profile_ae p] with x hx
      calc
        (S * profile p x - m)^2 ≤ (S * profile p x - m)^2 / profile p x :=
          (le_div_iff₀ hx).mpr (mul_le_of_le_one_right (sq_nonneg _) (profile_le p x))
        _ = _ := by field_simp; ring
    _ = _ := by
      rw [integral_add h₄ h₃, integral_sub h₁ h₂, integral_const,
        smul_eq_mul, integral_const_mul, integral_const_mul]
      unfold m S firstMoment inverseMoment
      ring

private lemma ratio_bound (p : Config) (hp : Function.Injective p) :
    1 + spread p / (σ.real univ)^3 ≤
      firstMoment p * inverseMoment p / (σ.real univ)^2 := by
  have hS := full_mass_pos
  have hI := moment_pos p
  have hle : firstMoment p ≤ σ.real univ := by
    have h := integral_mono
      ((profile_cont p).integrable_of_hasCompactSupport (μ := σ) (HasCompactSupport.of_compactSpace _))
      (integrable_const (μ := σ) (1 : ℝ)) (profile_le p)
    simpa [integral_const, firstMoment] using h
  have h := spread_bound p hp
  have hn := pos_of_mul_pos_right ((spread_pos p).trans_le h) hI.le
  have h' := h.trans (mul_le_mul_of_nonneg_right hle hn.le)
  field_simp
  linarith


private lemma area_eq (p : Config) (c : ℝ) :
    areaDensity p c = fun x => (2 / c) * (profile p x)⁻¹ := by
  ext x
  simp [areaDensity, gaussK, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

private lemma totalK (p : Config) (c : ℝ) (hc : 0 < c) :
    (∫ x, gaussK p c x * areaDensity p c x ∂σ) = -2 * σ.real univ := by
  calc
    _ = ∫ _ : TwoSphere, (-2 : ℝ) ∂σ := by
      apply integral_congr_ae
      filter_upwards [profile_ae p] with x hx
      unfold areaDensity gaussK
      field_simp
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

private lemma squaredK (p : Config) (c : ℝ) (hc : 0 < c) :
    (∫ x, gaussK p c x ^ 2 * areaDensity p c x ∂σ) = 2 * c * firstMoment p := by
  unfold firstMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [profile_ae p] with x hx
  unfold areaDensity gaussK
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_455971_c2.main := by
  have hS := full_mass_pos
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  obtain ⟨u, _⟩ := (ae_iff.mpr (by simp) : ∀ᵐ _x ∂σ, True).exists
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set Config).Nonempty from ⟨fun _ => u, mem_univ _⟩) spread_cont.continuousOn
  refine ⟨spread q / σ.real univ ^ 3, div_pos (spread_pos q) (by positivity), ?_⟩
  intro p hp c hc
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [area_eq]
    exact (inv_profile_int p hp).const_mul _
  · rw [totalK p c hc, mass]
    ring
  · rw [totalK p c hc, squaredK p c hc, area_eq, integral_const_mul]
    calc
      _ ≤ 1 + spread p / σ.real univ ^ 3 := by
        have h : spread q ≤ spread p := hq (mem_univ p)
        gcongr
      _ ≤ _ := (ratio_bound p hp).trans_eq (by
        unfold inverseMoment
        field_simp)

end

