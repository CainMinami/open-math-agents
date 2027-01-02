import OMAReductions.R_aist_complex_grothendieck_constant_R2_H3_R1

-- Step aist-complex-grothendieck-constant.R2.H3.R1.H1: hypothesis H1 of reduction aist-complex-grothendieck-constant.R2.H3.R1
-- Credit: @csjune

open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate

namespace OMA.P_aist_complex_grothendieck_constant_R2_H3_R1_H1

private lemma slitPlane_ae_eq_univ :
    (Complex.slitPlane : Set ℂ) =ᵐ[volume] Set.univ := by
  rw [MeasureTheory.ae_eq_univ]
  have hpre : Complex.slitPlaneᶜ = Complex.measurableEquivRealProd ⁻¹' polarCoord.sourceᶜ := rfl
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    polarCoord.open_source.measurableSet.compl.nullMeasurableSet]
  exact MeasureTheory.ae_eq_univ.mp polarCoord_source_ae_eq_univ

private lemma inter_Ioi_zero_ae_eq {s : Set ℝ} (hs : s ⊆ Set.Ici (0 : ℝ)) :
    (Set.Ioi (0 : ℝ) ∩ s : Set ℝ) =ᵐ[volume] s := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · exact measure_mono_null (fun x hx => absurd hx.1.2 hx.2) measure_empty
  · refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : ℝ))
    have h0 : 0 ≤ x := hs hx.1
    have hnot : ¬ 0 < x := fun hpos => hx.2 ⟨hpos, hx.1⟩
    exact Set.mem_singleton_iff.mpr (le_antisymm (le_of_not_gt hnot) h0)

private lemma inter_Ioo_neg_pi_pi_ae_eq {s : Set ℝ} (hs : s ⊆ Set.Ico (-Real.pi) Real.pi) :
    (Set.Ioo (-Real.pi) Real.pi ∩ s : Set ℝ) =ᵐ[volume] s := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · exact measure_mono_null (fun x hx => absurd hx.1.2 hx.2) measure_empty
  · refine measure_mono_null (fun x hx => ?_) (measure_singleton (-Real.pi))
    have hco := hs hx.1
    have hnot : ¬ (-Real.pi < x ∧ x < Real.pi) := fun hioo => hx.2 ⟨hioo, hx.1⟩
    have hle : x ≤ -Real.pi := by
      by_contra hgt
      exact hnot ⟨lt_of_not_ge hgt, hco.2⟩
    exact Set.mem_singleton_iff.mpr (le_antisymm hle hco.1)

private lemma polarCoord_symm_eq_mul_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma radial_cover (N : ℕ) {h : ℝ} (hh : 0 < h) {r : ℝ} (hr : 0 < r) :
    ∃ k : Fin (N + 1),
      r ∈ if k.val = N then Set.Ici ((k.val : ℝ) * h)
          else Set.Ico ((k.val : ℝ) * h) (((k.val : ℝ) + 1) * h) := by
  by_cases hbig : (N : ℝ) * h ≤ r
  · refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_⟩
    simp [hbig]
  · have hlt : r / h < N := (div_lt_iff₀ hh).mpr (lt_of_not_ge hbig)
    have hnn : 0 ≤ r / h := div_nonneg hr.le hh.le
    let k : ℕ := ⌊r / h⌋₊
    have hk_lt : k < N := (Nat.floor_lt hnn).mpr hlt
    refine ⟨⟨k, Nat.lt_succ_of_lt hk_lt⟩, ?_⟩
    simp only [Nat.ne_of_lt hk_lt, ↓reduceIte, Set.mem_Ico]
    constructor
    · exact (le_div_iff₀ hh).mp (Nat.floor_le hnn)
    · have h1 : r / h < (k : ℝ) + 1 := Nat.lt_floor_add_one (r / h)
      exact (div_lt_iff₀ hh).mp h1

private lemma radial_disjoint (N : ℕ) {h : ℝ} (hh : 0 < h) {k₁ k₂ : Fin (N + 1)} (hne : k₁ ≠ k₂) :
    Disjoint
      (if k₁.val = N then Set.Ici ((k₁.val : ℝ) * h)
       else Set.Ico ((k₁.val : ℝ) * h) (((k₁.val : ℝ) + 1) * h))
      (if k₂.val = N then Set.Ici ((k₂.val : ℝ) * h)
       else Set.Ico ((k₂.val : ℝ) * h) (((k₂.val : ℝ) + 1) * h)) := by
  have hval : k₁.val ≠ k₂.val := fun e => hne (Fin.ext e)
  rw [Set.disjoint_left]
  intro r hr₁ hr₂
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · have hne1 : k₁.val ≠ N := by omega
    simp only [hne1, ↓reduceIte, Set.mem_Ico] at hr₁
    have hle2 : (k₂.val : ℝ) * h ≤ r := by
      split_ifs at hr₂ with h2
      · exact hr₂
      · exact hr₂.1
    have hle12 : ((k₁.val : ℝ) + 1) ≤ (k₂.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : ((k₁.val : ℝ) + 1) * h ≤ (k₂.val : ℝ) * h := mul_le_mul_of_nonneg_right hle12 hh.le
    linarith [hr₁.2]
  · have hne2 : k₂.val ≠ N := by omega
    simp only [hne2, ↓reduceIte, Set.mem_Ico] at hr₂
    have hle1 : (k₁.val : ℝ) * h ≤ r := by
      split_ifs at hr₁ with h1
      · exact hr₁
      · exact hr₁.1
    have hle21 : ((k₂.val : ℝ) + 1) ≤ (k₁.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have : ((k₂.val : ℝ) + 1) * h ≤ (k₁.val : ℝ) * h := mul_le_mul_of_nonneg_right hle21 hh.le
    linarith [hr₂.2]

private lemma angle_cover {M : ℕ} (hM : 0 < M) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    let t := 2 * Real.pi / M
    ∃ m : Fin M, θ ∈ Set.Ico (-Real.pi + (m.val : ℝ) * t) (-Real.pi + ((m.val : ℝ) + 1) * t) := by
  intro t
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have htpos : 0 < t := div_pos (by positivity) hMpos
  have hnum_pos : 0 < θ + Real.pi := by linarith [hθ.1]
  have hnum_lt : θ + Real.pi < 2 * Real.pi := by linarith [hθ.2]
  have hq_nn : 0 ≤ (θ + Real.pi) / t := div_nonneg hnum_pos.le htpos.le
  have hq_lt : (θ + Real.pi) / t < M := by
    rw [div_lt_iff₀ htpos]
    have hMt : (M : ℝ) * t = 2 * Real.pi := by
      dsimp [t]
      field_simp [hMpos.ne']
    linarith
  let m : ℕ := ⌊(θ + Real.pi) / t⌋₊
  have hm_lt : m < M := (Nat.floor_lt hq_nn).mpr hq_lt
  refine ⟨⟨m, hm_lt⟩, ?_⟩
  simp only [Set.mem_Ico]
  constructor
  · have h1 : (m : ℝ) * t ≤ θ + Real.pi := (le_div_iff₀ htpos).mp (Nat.floor_le hq_nn)
    linarith
  · have h2 : θ + Real.pi < ((m : ℝ) + 1) * t :=
      (div_lt_iff₀ htpos).mp (Nat.lt_floor_add_one _)
    linarith

private lemma angle_disjoint {M : ℕ} (hM : 0 < M) {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) :
    let t := 2 * Real.pi / M
    Disjoint
      (Set.Ico (-Real.pi + (m₁.val : ℝ) * t) (-Real.pi + ((m₁.val : ℝ) + 1) * t))
      (Set.Ico (-Real.pi + (m₂.val : ℝ) * t) (-Real.pi + ((m₂.val : ℝ) + 1) * t)) := by
  intro t
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have htpos : 0 < t := div_pos (by positivity) hMpos
  have hval : m₁.val ≠ m₂.val := fun e => hne (Fin.ext e)
  rw [Set.disjoint_left]
  intro θ h₁ h₂
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · have hle : ((m₁.val : ℝ) + 1) ≤ (m₂.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : ((m₁.val : ℝ) + 1) * t ≤ (m₂.val : ℝ) * t := mul_le_mul_of_nonneg_right hle htpos.le
    linarith [h₁.2, h₂.1]
  · have hle : ((m₂.val : ℝ) + 1) ≤ (m₁.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have : ((m₂.val : ℝ) + 1) * t ≤ (m₁.val : ℝ) * t := mul_le_mul_of_nonneg_right hle htpos.le
    linarith [h₂.2, h₁.1]

end OMA.P_aist_complex_grothendieck_constant_R2_H3_R1_H1

theorem OMA.solution : OMA.R_aist_complex_grothendieck_constant_R2_H3_R1.H1 := by
  unfold OMA.R_aist_complex_grothendieck_constant_R2_H3_R1.H1
  dsimp only
  intro N M h hM hh
  let γ : Measure ℂ := (volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))
  let I := Fin (N + 1) × Fin M
  let R : I → Set ℝ := fun i =>
    if i.1.val = N then Set.Ici ((i.1.val : ℝ) * h)
    else Set.Ico ((i.1.val : ℝ) * h) (((i.1.val : ℝ) + 1) * h)
  let t : ℝ := 2 * Real.pi / M
  let Θ : I → Set ℝ := fun i =>
    Set.Ico (-Real.pi + (i.2.val : ℝ) * t) (-Real.pi + ((i.2.val : ℝ) + 1) * t)
  let S : I → Set ℂ := fun i =>
    Complex.slitPlane ∩ {z : ℂ | ‖z‖ ∈ R i ∧ Complex.arg z ∈ Θ i}
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have htpos : 0 < t := div_pos (by positivity) hMpos
  have hR_meas : ∀ i : I, MeasurableSet (R i) := by
    intro i
    dsimp [R]
    split_ifs
    · exact measurableSet_Ici
    · exact measurableSet_Ico
  have hΘ_meas : ∀ i : I, MeasurableSet (Θ i) := fun _ => measurableSet_Ico
  have hS_meas : ∀ i : I, MeasurableSet (S i) := by
    intro i
    refine Complex.polarCoord.open_source.measurableSet.inter ?_
    exact (measurable_norm (hR_meas i)).inter (Complex.measurable_arg (hΘ_meas i))
  have hS_disj : Set.Pairwise (↑(Finset.univ : Finset I)) (Function.onFun Disjoint S) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    by_cases h1 : i.1 = j.1
    · have h2 : i.2 ≠ j.2 := fun e => hij (Prod.ext h1 e)
      exact Set.disjoint_left.mp
        (OMA.P_aist_complex_grothendieck_constant_R2_H3_R1_H1.angle_disjoint hM h2)
        hzi.2.2 hzj.2.2
    · exact Set.disjoint_left.mp
        (OMA.P_aist_complex_grothendieck_constant_R2_H3_R1_H1.radial_disjoint N hh h1)
        hzi.2.1 hzj.2.1
  have hS_union : (⋃ i ∈ (Finset.univ : Finset I), S i) = Complex.slitPlane := by
    ext z
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.1
    · intro hz
      have hmem : Complex.polarCoord z ∈ Complex.polarCoord.target :=
        Complex.polarCoord.map_source hz
      rw [Complex.polarCoord_apply, Complex.polarCoord_target, Set.mem_prod] at hmem
      obtain ⟨k, hk⟩ :=
        OMA.P_aist_complex_grothendieck_constant_R2_H3_R1_H1.radial_cover N hh hmem.1
      obtain ⟨m, hm⟩ :=
        OMA.P_aist_complex_grothendieck_constant_R2_H3_R1_H1.angle_cover hM hmem.2
      exact ⟨(k, m), hz, hk, hm⟩
  have hslit_ae : (Complex.slitPlane : Set ℂ) =ᵐ[γ] Set.univ := by
    rw [MeasureTheory.ae_eq_univ]
    exact withDensity_absolutelyContinuous volume _
      (MeasureTheory.ae_eq_univ.mp
        OMA.P_aist_complex_grothendieck_constant_R2_H3_R1_H1.slitPlane_ae_eq_univ)
  refine ⟨fun i => γ.restrict (S i), fun i => Measure.restrict_le_self, ?_, ?_⟩
  · intro f hf
    calc
      (∫ z, f z ∂γ) = ∫ z in Set.univ, f z ∂γ := (MeasureTheory.setIntegral_univ).symm
      _ = ∫ z in Complex.slitPlane, f z ∂γ :=
        MeasureTheory.setIntegral_congr_set hslit_ae.symm
      _ = ∫ z in ⋃ i ∈ (Finset.univ : Finset I), S i, f z ∂γ := by rw [hS_union]
      _ = ∑ i : I, ∫ z in S i, f z ∂γ :=
        MeasureTheory.integral_biUnion_finset Finset.univ
          (fun i _ => hS_meas i) hS_disj (fun i _ => hf.integrableOn)
  · intro i a b _
    have hdens_meas : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)) := by
      fun_prop
    have hdens_lt : ∀ᵐ z ∂(volume : Measure ℂ).restrict (S i),
        ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi) < ∞ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have hstep1 :
        (∫ z in S i, z ^ a * conj z ^ b ∂γ) =
          ∫ z in S i, (Real.exp (-‖z‖ ^ 2) / Real.pi) • (z ^ a * conj z ^ b) ∂volume := by
      dsimp only [γ]
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hdens_meas hdens_lt _ (hS_meas i)]
      refine setIntegral_congr_fun (hS_meas i) fun z _ => ?_
      rw [ENNReal.toReal_ofReal (by positivity)]
    rw [hstep1, ← MeasureTheory.integral_indicator (hS_meas i),
      ← Complex.integral_comp_polarCoord_symm]
    let g₁ : ℝ → ℂ := fun r => ((r ^ (a + b + 1) * Real.exp (-r ^ 2) / Real.pi : ℝ) : ℂ)
    let g₂ : ℝ → ℂ := fun θ =>
      Complex.exp ((θ : ℂ) * Complex.I) ^ a * conj (Complex.exp ((θ : ℂ) * Complex.I)) ^ b
    have hstep2 :
        (∫ p in polarCoord.target,
            p.1 • (S i).indicator
              (fun z : ℂ => (Real.exp (-‖z‖ ^ 2) / Real.pi) • (z ^ a * conj z ^ b))
              (Complex.polarCoord.symm p)) =
          ∫ p in polarCoord.target, (R i ×ˢ Θ i).indicator (fun p => g₁ p.1 * g₂ p.2) p := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
      have hp' : p ∈ Complex.polarCoord.target := hp
      have hsrc : Complex.polarCoord.symm p ∈ Complex.slitPlane :=
        Complex.polarCoord.map_target hp'
      have hinv : Complex.polarCoord (Complex.polarCoord.symm p) = p :=
        Complex.polarCoord.right_inv hp'
      rw [Complex.polarCoord_apply] at hinv
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := congrArg Prod.fst hinv
      have harg : Complex.arg (Complex.polarCoord.symm p) = p.2 := congrArg Prod.snd hinv
      have hmem : Complex.polarCoord.symm p ∈ S i ↔ p ∈ R i ×ˢ Θ i := by
        simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, hsrc, true_and,
          hnorm, harg]
      by_cases hpi : p ∈ R i ×ˢ Θ i
      · rw [Set.indicator_of_mem (hmem.mpr hpi), Set.indicator_of_mem hpi]
        rw [hnorm, OMA.P_aist_complex_grothendieck_constant_R2_H3_R1_H1.polarCoord_symm_eq_mul_exp]
        dsimp [g₁, g₂]
        simp only [mul_pow, map_mul, Complex.conj_ofReal, pow_add, pow_one]
        push_cast
        ring
      · rw [Set.indicator_of_notMem (mt hmem.mp hpi), Set.indicator_of_notMem hpi, smul_zero]
    rw [hstep2, MeasureTheory.setIntegral_indicator ((hR_meas i).prod (hΘ_meas i))]
    have hR_sub : R i ⊆ Set.Ici (0 : ℝ) := by
      dsimp [R]
      split_ifs
      · exact Set.Ici_subset_Ici.mpr (mul_nonneg (Nat.cast_nonneg _) hh.le)
      · exact fun r hr => le_trans (mul_nonneg (Nat.cast_nonneg _) hh.le) hr.1
    have hΘ_sub : Θ i ⊆ Set.Ico (-Real.pi) Real.pi := by
      intro θ hθ
      simp only [Θ, Set.mem_Ico] at hθ ⊢
      constructor
      · have hnn : 0 ≤ (i.2.val : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) htpos.le
        linarith [hθ.1]
      · have hle : ((i.2.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast i.2.isLt
        have hmul : ((i.2.val : ℝ) + 1) * t ≤ (M : ℝ) * t :=
          mul_le_mul_of_nonneg_right hle htpos.le
        have hMt : (M : ℝ) * t = 2 * Real.pi := by
          dsimp [t]
          field_simp [hMpos.ne']
        linarith [hθ.2]
    have hinter : polarCoord.target ∩ (R i ×ˢ Θ i) =
        (Set.Ioi (0 : ℝ) ∩ R i) ×ˢ (Set.Ioo (-Real.pi) Real.pi ∩ Θ i) := by
      rw [polarCoord_target, Set.prod_inter_prod]
    have hae_R : (Set.Ioi (0 : ℝ) ∩ R i : Set ℝ) =ᵐ[volume] R i :=
      OMA.P_aist_complex_grothendieck_constant_R2_H3_R1_H1.inter_Ioi_zero_ae_eq hR_sub
    have hae_Θ : (Set.Ioo (-Real.pi) Real.pi ∩ Θ i : Set ℝ) =ᵐ[volume] Θ i :=
      OMA.P_aist_complex_grothendieck_constant_R2_H3_R1_H1.inter_Ioo_neg_pi_pi_ae_eq hΘ_sub
    rw [hinter, Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod_mul g₁ g₂
        (Set.Ioi (0 : ℝ) ∩ R i) (Set.Ioo (-Real.pi) Real.pi ∩ Θ i),
      MeasureTheory.setIntegral_congr_set hae_R,
      MeasureTheory.setIntegral_congr_set hae_Θ]
    dsimp [g₁, g₂]
    congr 1
    exact integral_ofReal
