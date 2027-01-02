import OMAStatements.S_mo_220167_c2

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_220167_c2.main := by
  intro E E' _ _ _ _ _ _ g _ _
  constructor
  · -- (→) Commuting with probability integrals implies g is affine
    intro hcomm
    have hconv : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ x y : E,
        g (t • x + (1 - t) • y) = t • g x + (1 - t) • g y := by
      intro t ht0 ht1 x y
      let μ : Measure Bool :=
        ENNReal.ofReal t • Measure.dirac true + ENNReal.ofReal (1 - t) • Measure.dirac false
      have hprob : IsProbabilityMeasure μ := by
        constructor
        simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add ht0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
      let f : Bool → E := fun b => if b then x else y
      have hint_f : Integrable f μ := Integrable.of_finite
      have hint_gf : Integrable (fun ω => g (f ω)) μ := Integrable.of_finite
      have heq := hcomm Bool μ f hint_f hint_gf
      have hint_eval : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
          (φ : Bool → F), ∫ ω, φ ω ∂μ = t • φ true + (1 - t) • φ false := by
        intro F _ _ _ φ
        haveI : IsFiniteMeasure (ENNReal.ofReal t • Measure.dirac true) := ⟨by simp⟩
        haveI : IsFiniteMeasure (ENNReal.ofReal (1 - t) • Measure.dirac false) := ⟨by simp⟩
        simp only [μ]
        rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
            integral_smul_measure, integral_smul_measure,
            integral_dirac, integral_dirac,
            ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (by linarith)]
      rw [hint_eval f, hint_eval (fun ω => g (f ω))] at heq
      simpa [f] using heq
    let b : E' := g 0
    let Lfun : E → E' := fun x => g x - b
    have hL0 : Lfun 0 = 0 := sub_self (g 0)
    have hLconv : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ x y : E,
        Lfun (t • x + (1 - t) • y) = t • Lfun x + (1 - t) • Lfun y := by
      intro t ht0 ht1 x y
      simp only [Lfun, hconv t ht0 ht1 x y, smul_sub]
      have hb : t • b + (1 - t) • b = b := by rw [← add_smul, add_sub_cancel, one_smul]
      conv_lhs => rw [← hb]
      abel
    have hLsmul01 : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ x : E, Lfun (t • x) = t • Lfun x := by
      intro t ht0 ht1 x
      have h := hLconv t ht0 ht1 x 0
      simpa [hL0] using h
    have hLsmul_nonneg : ∀ (c : ℝ), 0 ≤ c → ∀ x : E, Lfun (c • x) = c • Lfun x := by
      intro c hc x
      by_cases h1 : c ≤ 1
      · exact hLsmul01 c hc h1 x
      · have hcpos : 0 < c := by linarith
        have hinv0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc
        have hinv1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have h := hLsmul01 c⁻¹ hinv0 hinv1 (c • x)
        rw [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul] at h
        have h' := congrArg (c • ·) h
        rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul] at h'
        exact h'.symm
    have hLadd : ∀ x y : E, Lfun (x + y) = Lfun x + Lfun y := by
      intro x y
      have hmid := hLconv (1 / 2) (by norm_num) (by norm_num) x y
      have hhalf : Lfun ((1 / 2 : ℝ) • (x + y)) = (1 / 2 : ℝ) • Lfun (x + y) :=
        hLsmul01 (1 / 2) (by norm_num) (by norm_num) (x + y)
      rw [smul_add] at hhalf
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hmid
      rw [hmid] at hhalf
      have h2 := congrArg ((2 : ℝ) • ·) hhalf
      simp only [smul_add, smul_smul] at h2
      norm_num at h2
      exact h2.symm
    have hLneg : ∀ x : E, Lfun (-x) = -Lfun x := by
      intro x
      have h := hLadd x (-x)
      rw [add_neg_cancel, hL0] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    have hLsmul : ∀ (c : ℝ) (x : E), Lfun (c • x) = c • Lfun x := by
      intro c x
      by_cases hc : 0 ≤ c
      · exact hLsmul_nonneg c hc x
      · have hneg : 0 ≤ -c := by linarith
        have h := hLsmul_nonneg (-c) hneg x
        rw [neg_smul, hLneg, neg_smul] at h
        exact neg_inj.mp h
    refine ⟨⟨⟨Lfun, hLadd⟩, hLsmul⟩, b, fun x => ?_⟩
    simp [Lfun]
  · -- (←) Affine implies commuting with probability integrals
    rintro ⟨L, b, hg⟩ Ω _ μ _ f hf _
    have hLcont : Continuous L := LinearMap.continuous_of_finiteDimensional L
    let Lc : E →L[ℝ] E' := ⟨L, hLcont⟩
    have hcomp : ∫ ω, L (f ω) ∂μ = L (∫ ω, f ω ∂μ) := Lc.integral_comp_comm hf
    have hfg : (fun ω => g (f ω)) = fun ω => Lc (f ω) + b := funext fun ω => hg (f ω)
    rw [hg, hfg, integral_add (Lc.integrable_comp hf) (integrable_const b)]
    change L (∫ ω, f ω ∂μ) + b = (∫ ω, L (f ω) ∂μ) + ∫ _ : Ω, b ∂μ
    rw [hcomp, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
