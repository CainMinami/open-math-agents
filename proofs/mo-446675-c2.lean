import OMAStatements.S_mo_446675_c2
open MeasureTheory OMA.S_mo_446675_c2

private theorem hit {p : Torus → Prop} (hp : ∀ᵐ x ∂volume, p x)
    {A : Set Torus} (ha : IsOpen A) (hn : A.Nonempty) : ∃ x ∈ A, p x := by
  by_contra! hh
  exact (ha.measure_pos volume hn).ne' (measure_mono_null (s := A)
    (fun x hx => hh x hx) (ae_iff.mp hp))

theorem OMA.solution : type_of% @OMA.S_mo_446675_c2.main := by
  intro w μ inst hμ T hc U V hu hv nu nv hd
  classical
  let f : H := indicatorConstLp 2 hu.measurableSet (measure_lt_top volume U).ne (1 : ℝ)
  let a := fun u : Smooth => Real.cos (T u.val)
  have ca : Continuous a := Real.continuous_cos.comp hc
  have ia : Integrable a μ := Integrable.of_bound ca.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => by simpa [a] using Real.abs_cos_le_one (T u.val))
  have ic : Integrable (fun u : Smooth => Complex.exp ((T u.val : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc).mul (continuous_const (y := Complex.I)))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => by simp)
  let c := Real.exp (exponent w T)
  have cp : 0 < c := Real.exp_pos _
  have avg : (∫ u, a u ∂μ) = c := by
    have e := congrArg Complex.re (hμ T hc)
    have er := (integral_re ic).trans e
    simpa [a, c, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_re] using er
  have eq : (∫ u, a u • f ∂μ) = c • f := by rw [integral_smul_const, avg]
  have hf : f =ᵐ[volume] U.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  refine ⟨ca.smul continuous_const, ia.smul_const f, eq, ?_, ?_⟩
  · intro hne
    have fn : f ≠ 0 := by
      intro h
      rw [h] at hf
      obtain ⟨x, hx, he⟩ := hit ((Lp.coeFn_zero ℝ 2 (volume : Measure Torus)).symm.trans hf) hu nu
      simp [hx] at he
    let z : Smooth := ⟨0, contDiff_const, fun _ _ => rfl⟩
    by_contra! hall
    have ec : (∫ u, a u • f ∂μ) = f := by
      calc
        _ = ∫ _ : Smooth, a z • f ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun u => hall u z)
        _ = f := by simp [a, z]
    have hcf : (c - 1) • f = 0 := by rw [sub_smul, one_smul, ← eq, ec, sub_self]
    exact (ne_of_lt (Real.exp_lt_one_iff.mpr hne)) (sub_eq_zero.mp ((smul_eq_zero.mp hcf).resolve_right fn))
  change ¬ regular (∫ u, a u • f ∂μ)
  rw [eq]
  rintro ⟨g, cg, hg⟩
  have he : ∀ᵐ x ∂volume, g x = if x ∈ U then c else 0 := by
    filter_upwards [hg, Lp.coeFn_smul c f, hf] with x hx hy hz
    rw [hx, hy]
    change c * f x = _
    change f x = _ at hz
    rw [hz]
    by_cases h : x ∈ U <;> simp [h]
  obtain ⟨x, hx, ex⟩ := hit he hu nu
  obtain ⟨y, hy, ey⟩ := hit he hv nv
  rw [if_pos hx] at ex
  rw [if_neg (Set.disjoint_right.mp hd hy)] at ey
  obtain ⟨z, hz⟩ := intermediate_value_univ y x cg (show c / 2 ∈ Set.Icc (g y) (g x) from
    ⟨by linarith, by linarith⟩)
  obtain ⟨t, ht, et⟩ := hit he (isOpen_Ioo.preimage cg)
    (show (g ⁻¹' Set.Ioo 0 c).Nonempty from ⟨z, by change 0 < g z ∧ g z < c; constructor <;> linarith⟩)
  change 0 < g t ∧ g t < c at ht
  split at et <;> linarith
