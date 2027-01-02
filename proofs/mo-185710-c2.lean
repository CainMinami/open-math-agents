import OMAStatements.S_mo_185710_c2
open MeasureTheory ComplexConjugate OMA.S_mo_185710_c2

private lemma collapse (Ψ : ℝ × ℝ → ℂ) (u v a : ℝ) (ha : 0 < a) (c : ℂ) :
    (∫ s : ℝ, (a : ℂ)⁻¹ * c * conj (Ψ (u, (v-s)/a))) =
      c * conj (marginal Ψ u) := by
  rw [integral_const_mul, integral_conj,
    integral_sub_left_eq_self (fun y : ℝ => Ψ (u, y/a)) volume v,
    Measure.integral_comp_div (fun y => Ψ (u, y)) a,
    abs_of_pos ha, Complex.real_smul, map_mul, Complex.conj_ofReal]
  unfold marginal
  have h : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

private lemma project (f : ℂ → ℂ) (θ : Circle) (w : ℝ → ℂ)
    (hi : Integrable (fun x => f x * w ((rotation θ).symm x).re)) :
    (∫ x, f x * w ((rotation θ).symm x).re) = ∫ t, radon θ f t * w t := by
  let e : (ℝ × ℝ) ≃ᵐ ℂ :=
    Complex.measurableEquivRealProd.symm.trans (rotation θ).toMeasurableEquiv
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (rotation θ).measurePreserving.comp Complex.volume_preserving_equiv_real_prod.symm
  let g := fun x => f x * w ((rotation θ).symm x).re
  have hg : Integrable (g ∘ e) (volume.prod volume) :=
    (he.integrable_comp hi.aestronglyMeasurable).mpr hi
  refine (he.integral_comp e.measurableEmbedding g).symm.trans ?_
  refine (integral_prod (g ∘ e) hg).trans ?_
  congr 1 with t
  unfold radon
  rw [← integral_mul_const]
  congr 1 with s
  change f (rotation θ ⟨t,s⟩) * w ((rotation θ).symm (rotation θ ⟨t,s⟩)).re = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem OMA.solution : type_of% @OMA.S_mo_185710_c2.main := by
  intro Ψ hΨ kΨ mΨ
  constructor
  · have hi : Integrable Ψ (volume.prod volume) := hΨ.integrable_of_hasCompactSupport kΨ
    exact (integral_prod Ψ hi).symm.trans mΨ
  intro f hf kf θ a b ha
  let r := (rotation θ).symm
  let w := fun t : ℝ => conj (marginal Ψ ((t-b)/a))
  let K := fun (s : ℝ) (x : ℂ) =>
    (a : ℂ)⁻¹ * f x * conj (Ψ (((r x).re-b)/a, ((r x).im-s)/a))
  have hc : Continuous (Function.uncurry K) := by
    unfold Function.uncurry K
    fun_prop
  have hk : HasCompactSupport (Function.uncurry K) := by
    let P := fun p : ℂ × (ℝ × ℝ) => ((r p.1).im - a * p.2.2, p.1)
    have cp : Continuous P := by unfold P; fun_prop
    apply HasCompactSupport.of_support_subset_isCompact
      ((IsCompact.prod kf kΨ).image cp)
    rintro ⟨s,x⟩ hx
    change K s x ≠ 0 at hx
    refine ⟨(x, (((r x).re-b)/a, ((r x).im-s)/a)), ⟨subset_tsupport f ?_,
      subset_tsupport Ψ ?_⟩, ?_⟩
    · intro h
      change f x = 0 at h
      simp [K, h] at hx
    · intro h
      change Ψ (((r x).re-b)/a, ((r x).im-s)/a) = 0 at h
      simp [K, h] at hx
    · unfold P
      dsimp
      congr 1
      field_simp
      ring
  have hi : Integrable (Function.uncurry K) (volume.prod volume) :=
    hc.integrable_of_hasCompactSupport hk
  have hK : ∀ x, (∫ s, K s x) = f x * w (r x).re :=
    fun x => collapse Ψ _ _ a ha (f x)
  constructor
  · calc
      radon θ (wavelet₂ Ψ f θ a) b = ∫ s, ∫ x, K s x := by
        unfold radon wavelet₂
        congr 1 with s
        congr 1 with x
        rw [map_sub, LinearIsometryEquiv.symm_apply_apply, Complex.sub_re, Complex.sub_im]
      _ = ∫ x, ∫ s, K s x := integral_integral_swap (f := K) hi
      _ = _ := by
        simp_rw [hK]
        unfold ridgelet
        have hs : (Real.sqrt a : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ha).ne'
        rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  · unfold ridgelet wavelet₁
    apply congrArg ((Real.sqrt a : ℂ)⁻¹ * ·)
    apply project f θ w
    have hj : Integrable (fun x => ∫ s, K s x) := hi.integral_prod_right
    simp_rw [hK] at hj
    exact hj
