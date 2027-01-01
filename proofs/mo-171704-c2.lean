import OMAStatements.S_mo_171704_c2

noncomputable section
open MeasureTheory OMA.S_mo_171704_c2
open scoped ContDiff

section LineCounterexample

private abbrev Ω₀ := (Set.univ : Set ℝ)
private abbrev b₀ := (Module.Basis.singleton Unit ℝ)
private abbrev H₀ := H volume Ω₀
private abbrev V₀ := V volume Ω₀ b₀
private abbrev D₀ := Vstar volume Ω₀ b₀
private abbrev val₂ := testValue volume Ω₀
private abbrev der₂ := testPartial volume Ω₀ b₀

private lemma val_ae (g : Test Ω₀) : (⇑(val₂ g)) =ᵐ[volume] g.val := by
  have h : (⇑(val₂ g)) =ᵐ[volume.restrict Ω₀] g.val := MemLp.coeFn_toLp _
  simpa only [Ω₀, Measure.restrict_univ] using h

private lemma der_ae (g : Test Ω₀) (i : Unit) :
    (⇑(der₂ g i)) =ᵐ[volume] deriv g.val := by
  have h : (⇑(der₂ g i)) =ᵐ[volume.restrict Ω₀]
      fun x => fderiv ℝ g.val x (b₀ i) := MemLp.coeFn_toLp _
  simpa only [Ω₀, b₀, Measure.restrict_univ, Module.Basis.singleton_apply, fderiv_apply_one_eq_deriv] using h

private lemma pairing {a c : H₀} {f g : ℝ → ℝ}
    (ha : (⇑a) =ᵐ[volume] f) (hc : (⇑c) =ᵐ[volume] g) :
    inner ℝ a c = ∫ x, f x * g x := by
  rw [L2.inner_def, setIntegral_univ]
  apply integral_congr_ae
  filter_upwards [ha, hc] with x hx hy
  rw [Real.inner_apply, hx, hy]

private lemma norm_sq {a : H₀} {f : ℝ → ℝ} (ha : (⇑a) =ᵐ[volume] f) :
    ‖a‖ ^ 2 = ∫ x, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, pairing ha ha]
  simp only [sq]

private lemma test_mem (g : Test Ω₀) : MemLp g.val 2 volume :=
  g.property.1.continuous.memLp_of_hasCompactSupport g.property.2.1

private lemma deriv_mem (g : Test Ω₀) : MemLp (deriv g.val) 2 volume :=
  (g.property.1.continuous_deriv (by simp)).memLp_of_hasCompactSupport g.property.2.1.deriv

/-- 将实线上的测试函数及其经典导数放入弱导数的图中。 -/
private def liftTest (g : Test Ω₀) : V₀ :=
  ⟨(val₂ g, der₂ g), by
    intro ψ i
    change inner ℝ (der₂ ψ i) (val₂ g) = -inner ℝ (val₂ ψ) (der₂ g i)
    rw [real_inner_comm, real_inner_comm (der₂ g i), pairing (val_ae g) (der_ae ψ i),
      pairing (der_ae g i) (val_ae ψ)]
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (g.property.1.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (ψ.property.1.differentiable (by simp) x).hasDerivAt)
      ((test_mem g).integrable_mul (deriv_mem ψ))
      ((deriv_mem g).integrable_mul (test_mem ψ))
      ((test_mem g).integrable_mul (test_mem ψ))⟩

private def stretch (g : Test Ω₀) (r : ℝ) (hr : 0 < r) : Test Ω₀ :=
  ⟨fun x => g.val (x / r), g.property.1.comp (contDiff_id.div_const r),
    by
      simpa only [Function.comp_def, Homeomorph.coe_mulRight₀, div_eq_mul_inv] using
        g.property.2.1.comp_homeomorph (Homeomorph.mulRight₀ r⁻¹ (inv_ne_zero hr.ne')),
    Set.subset_univ _⟩

private lemma stretch_deriv (g : Test Ω₀) (r : ℝ) (hr : 0 < r) (x : ℝ) :
    deriv (stretch g r hr).val x = deriv g.val (x / r) * (1 / r) := by
  exact ((g.property.1.differentiable (by simp) (x / r)).hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const r)).deriv

private lemma value_scale (g : Test Ω₀) (r : ℝ) (hr : 0 < r) :
    ‖val₂ (stretch g r hr)‖ ^ 2 = r * ‖val₂ g‖ ^ 2 := by
  rw [norm_sq (val_ae _), norm_sq (val_ae g)]
  simpa only [abs_of_pos hr, smul_eq_mul, stretch] using
    Measure.integral_comp_div (fun x => (g.val x) ^ 2) r

private lemma deriv_scale (g : Test Ω₀) (r : ℝ) (hr : 0 < r) (i : Unit) :
    ‖der₂ (stretch g r hr) i‖ ^ 2 = ‖der₂ g i‖ ^ 2 / r := by
  rw [norm_sq (der_ae _ i), norm_sq (der_ae g i)]
  simp_rw [stretch_deriv, mul_pow]
  rw [integral_mul_const, Measure.integral_comp_div (fun x => (deriv g.val x) ^ 2) r,
    abs_of_pos hr, smul_eq_mul]
  field_simp

private def energy (g : Test Ω₀) := ‖val₂ g‖ ^ 2 + ‖der₂ g ()‖ ^ 2

private lemma stretch_bound (g : Test Ω₀) (r : ℝ) (hr : 0 < r) (hr1 : 1 ≤ r) :
    ‖liftTest (stretch g r hr)‖ ≤ Real.sqrt (r * energy g) := by
  change ‖(val₂ (stretch g r hr), der₂ (stretch g r hr))‖ ≤ _
  rw [Prod.norm_def]
  refine max_le (Real.le_sqrt_of_sq_le ?_) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 ?_)
  · rw [value_scale]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hr.le
  · rintro ⟨⟩
    apply Real.le_sqrt_of_sq_le
    rw [deriv_scale]
    calc
      _ ≤ ‖der₂ g ()‖ ^ 2 := div_le_self (sq_nonneg _) hr1
      _ ≤ energy g := le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ _ := le_mul_of_one_le_left (by unfold energy; positivity) hr1

/-- 常数分布 1 在 H¹ 范数下无界。取积分为 1 的光滑函数，
伸缩后积分为 r，H¹ 范数至多为常数乘 √r。 -/
private lemma no_constant (L : D₀) (hL : ∀ g : Test Ω₀, L (liftTest g) = ∫ x, g.val x) :
    False := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : Test Ω₀ := ⟨bump.normed volume, bump.contDiff_normed, bump.hasCompactSupport_normed,
    Set.subset_univ _⟩
  have hg : ∫ x, g.val x = 1 := bump.integral_normed
  let r := ‖L‖ ^ 2 * energy g + 1
  have he : 0 ≤ energy g := by unfold energy; positivity
  have hr1 : 1 ≤ r := le_add_of_nonneg_left (by positivity)
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hI : L (liftTest (stretch g r hr)) = r := by
    rw [hL]
    change (∫ x, g.val (x / r)) = r
    rw [Measure.integral_comp_div, hg, abs_of_pos hr, smul_eq_mul, mul_one]
  have hb := L.le_of_opNorm_le_of_le le_rfl (stretch_bound g r hr hr1)
  rw [hI, Real.norm_eq_abs, abs_of_pos hr] at hb
  have hs := pow_le_pow_left₀ hr.le hb 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hr.le he)] at hs
  have hlt : ‖L‖ ^ 2 * energy g < r := lt_add_one _
  nlinarith [mul_lt_mul_of_pos_left hlt hr]

/-- 对任意 L² 函数 h，h + 1 都没有全局的 H¹ 对偶表示。 -/
private lemma no_translate (h : H₀) (z : D₀) :
    ¬ Represents volume Ω₀ b₀ (fun x => h x + 1) z := by
  intro hz
  apply no_constant (z - pivot volume Ω₀ b₀ h)
  intro g
  have hmem : MemLp (⇑h) 2 volume := by
    simpa only [Ω₀, Measure.restrict_univ] using Lp.memLp h
  have hprod : Integrable (fun x => h x * g.val x) volume :=
    hmem.integrable_mul (test_mem g)
  have hpair : pivot volume Ω₀ b₀ h (liftTest g) = ∫ x, h x * g.val x :=
    pairing (a := h) (f := ⇑h) (Filter.EventuallyEq.refl _ _) (val_ae g)
  rw [sub_apply, hz.1 g (liftTest g) rfl, hpair, setIntegral_univ]
  simp_rw [add_mul, one_mul]
  rw [integral_add hprod (g.property.1.continuous.integrable_of_hasCompactSupport
    g.property.2.1), add_sub_cancel_left]

/-- 平移的乘子是恒等映射，对任意轨道以及所有测试向量均满足乘子条件。 -/
private lemma translate_product (T : ℝ) (u v : ℝ → V₀) (hv : TimeL2 T v) :
    ProductRep volume Ω₀ b₀ T (fun s => s + 1) u v v := by
  refine ⟨hv, Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun x => ?_⟩
  simp only [deriv_add_const, deriv_id'', one_mul]

private lemma zero_time (F : Type) [NormedAddCommGroup F] :
    TimeL2 1 (fun _ => (0 : F)) :=
  MemLp.zero'

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_171704_c2.main) := by
  intro chain
  have hshift : Differentiable ℝ (fun s : ℝ => s + 1) :=
    differentiable_id.add_const _
  have hbound : ∃ M : ℝ, ∀ s, |deriv (fun y : ℝ => y + 1) s| ≤ M := by
    exact ⟨1, fun s => by simp only [deriv_add_const, deriv_id'', abs_one, le_refl]⟩
  have htime : (ae (timeMeasure 1)).NeBot :=
    ae_restrict_neBot.mpr (by simp [Real.volume_Ioo])
  have impossible (u : ℝ → V₀) (du : ℝ → D₀)
      (hu : TimeL2 1 u) (hdu : TimeL2 1 du)
      (hw : WeakTimeDeriv volume Ω₀ b₀ 1
        (fun t => pivot volume Ω₀ b₀ (inclusion volume Ω₀ b₀ (u t))) du) : False := by
    obtain ⟨z, _, _, hz, _⟩ :=
      chain ℝ volume Ω₀ isOpen_univ Unit b₀ 1 zero_lt_one u du hu hdu hw
        (fun s => s + 1) hshift hbound (fun v hv => ⟨v, translate_product 1 u v hv⟩)
    obtain ⟨t, ht⟩ := hz.exists
    exact no_translate (inclusion volume Ω₀ b₀ (u t)) (z t) ht
  apply impossible (fun _ => 0) (fun _ => 0) (zero_time V₀) (zero_time D₀)
  intro φ
  simp [pivot]

end LineCounterexample
