import OMAStatements.S_mo_140292_c2
/- The calculation for Re s > 1 adapts the original mo-140292 proof by @zarnab222-dev. -/

namespace ZetaIntegral

open MeasureTheory

lemma F_eq (t : ℝ) (ht : 0 ≤ t) (hn : ∀ n : ℕ, t ≠ n) :
    OMA.S_mo_140292_c2.F t = t - (Nat.floor t : ℝ) := by
  unfold OMA.S_mo_140292_c2.F
  set n := Nat.floor t with hn'
  set u := t - (n : ℝ) with hu
  have h1 : (n : ℝ) ≤ t := Nat.floor_le ht
  have h2 : t < n + 1 := Nat.lt_floor_add_one t
  have hne : t ≠ n := hn n
  have hu0 : 0 < u := by
    have : (n : ℝ) < t := lt_of_le_of_ne h1 (Ne.symm hne)
    linarith
  have hu1 : u < 1 := by linarith
  have hpi := Real.pi_pos
  have ht' : Real.pi * t = Real.pi * u + n * Real.pi := by rw [hu]; ring
  have hsin : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hcot : Real.cot (Real.pi * t) = Real.tan (Real.pi / 2 - Real.pi * u) := by
    rw [Real.cot_eq_cos_div_sin, ht', Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi,
      Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    have : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  rw [hcot, Real.arctan_tan (by nlinarith) (by nlinarith)]
  field_simp
  ring

open OMA.S_mo_140292_c2 Filter Topology Set Asymptotics

lemma rightHalf (s : ℂ) (hs : 1 < s.re) : Z s = riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s = 1 := by linear_combination h
    rw [this] at hs; simp at hs
  have hζ : riemannZeta s =
      s * ∫ t in Set.Ioi (1 : ℝ), ((Nat.floor t : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← LSeries_one_eq_riemannZeta hs]
    rw [LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hs]
    · congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp
    · apply Asymptotics.isBigO_of_le
      intro n
      simp
  have hA : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1)) = 1 / s := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
    have : -(s + 1) + 1 = -s := by ring
    rw [this]
    simp
  have hB : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
    simp
    have : (-s + 1) = -(s - 1) := by ring
    rw [this, div_neg, neg_div, neg_neg, one_div]
  have iA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have iB : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have iC : IntegrableOn (fun t : ℝ => ((Nat.floor t : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) := by
    refine Integrable.mono' (show Integrable (fun t : ℝ => (t : ℂ) ^ (-s))
      (volume.restrict (Set.Ioi 1)) from iB).norm ?_ ?_
    · apply AEStronglyMeasurable.mul
      · exact (Measurable.comp (by fun_prop) (Nat.measurable_floor (R := ℝ))).aestronglyMeasurable
      · exact iA.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
      rw [norm_mul, Complex.norm_natCast]
      have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * (t : ℂ) := by
        have h3 : (t : ℂ) ^ (-(s + 1) + 1) = (t : ℂ) ^ (-(s + 1)) * (t : ℂ) ^ (1 : ℂ) :=
          Complex.cpow_add _ _ (by exact_mod_cast ht0.ne')
        rw [Complex.cpow_one] at h3
        rw [← h3]
        ring_nf
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, mul_comm]
      apply mul_le_mul_of_nonneg_left (Nat.floor_le ht0.le) (norm_nonneg _)
  have hcount : (Set.range (fun n : ℕ => (n : ℝ))).Countable := Set.countable_range _
  have hae : (fun t : ℝ => ((1 / 2 - OMA.S_mo_140292_c2.F t : ℝ) : ℂ) / (t : ℂ) ^ (s + 1))
      =ᵐ[volume.restrict (Set.Ioi 1)]
      (fun t : ℝ => (1 / 2 : ℂ) * (t : ℂ) ^ (-(s + 1)) - (t : ℂ) ^ (-s) +
        ((Nat.floor t : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    have hnull : volume (Set.range (fun n : ℕ => (n : ℝ))) = 0 := hcount.measure_zero _
    have : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Set.range (fun n : ℕ => (n : ℝ)) :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [this] with t htn ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hn : ∀ n : ℕ, t ≠ n := fun n h => htn ⟨n, h.symm⟩
    rw [ZetaIntegral.F_eq t ht0.le hn]
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * (t : ℂ) := by
      have h3 : (t : ℂ) ^ (-(s + 1) + 1) = (t : ℂ) ^ (-(s + 1)) * (t : ℂ) ^ (1 : ℂ) :=
        Complex.cpow_add _ _ htc
      rw [Complex.cpow_one] at h3
      rw [← h3]
      ring_nf
    rw [e, Complex.cpow_neg, div_eq_mul_inv]
    push_cast
    ring
  unfold Z integrand
  rw [integral_congr_ae hae, integral_add _ iC, integral_sub _ iB, integral_const_mul, hA, hB, hζ]
  · field_simp
    ring
  · exact iA.const_mul _
  · exact (iA.const_mul _).sub iB

noncomputable def wave : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (fun x => ((1 / 2 - F x : ℝ) : ℂ))

lemma bound (x : ℝ) : ‖wave x‖ ≤ 1 := by
  unfold wave
  by_cases h : x ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs]
    unfold F
    rw [show ∀ y : ℝ, 1 / 2 - (-y / Real.pi + 1 / 2) = y / Real.pi by intro y; ring,
      abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos, one_mul]
    exact (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le.trans
      (by linarith [Real.pi_pos])
  · simp [indicator_of_notMem h]

lemma transform (s : ℂ) :
    (fun x : ℝ => (x : ℂ) ^ (-s - 1) • wave x) = (Ioi 1).indicator (integrand s) := by
  ext x : 1
  unfold wave integrand
  by_cases h : x ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul, show -s - 1 = -(s + 1) by ring,
      Complex.cpow_neg, mul_comm, ← div_eq_mul_inv]
  · simp [indicator_of_notMem h]

lemma regular (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (integrand s) (Ioi 1) ∧ DifferentiableAt ℂ (mellin wave) (-s) := by
  have hl : LocallyIntegrableOn wave (Ioi 0) := by
    refine (locallyIntegrableOn_const (1 : ℝ)).mono ?_ (Eventually.of_forall fun x => ?_)
    · apply Measurable.aestronglyMeasurable
      unfold wave F
      simp only [Real.cot_eq_cos_div_sin]
      refine Measurable.indicator ?_ measurableSet_Ioi
      fun_prop
    · simpa using bound x
  have ht : wave =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    apply isBigO_of_le
    intro x
    simpa using bound x
  have hb : wave =O[𝓝[>] 0] (fun x : ℝ => x ^ (-((-s).re - 1))) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx
    have h : x ∉ Ioi (1 : ℝ) := not_lt.mpr (le_of_lt hx)
    simp [wave, indicator_of_notMem h]
  have h1 : (-s).re < 0 := by simpa
  have h2 : (-s).re - 1 < (-s).re := by linarith
  refine ⟨?_, mellin_differentiableAt_of_isBigO_rpow hl ht h1 hb h2⟩
  have hi := mellinConvergent_of_isBigO_rpow hl ht h1 hb h2
  rw [MellinConvergent, transform, integrableOn_indicator_iff measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)] at hi
  exact hi

noncomputable def part (s : ℂ) := 1 / 2 + s * mellin wave (-s)

lemma splitZ (s : ℂ) (hne : s ≠ 1) : Z s = (s - 1)⁻¹ + part s := by
  unfold Z part mellin
  rw [transform, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  have : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

lemma identity : EqOn part riemannZeta₀ {s : ℂ | 0 < s.re} := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ part {s : ℂ | 0 < s.re} := by
    intro s hs
    exact (differentiableAt_const _ |>.add (differentiableAt_id.mul
      ((regular s hs).2.comp s differentiableAt_id.neg))).differentiableWithinAt
  refine (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (differentiable_riemannZeta₀.differentiableOn.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with s hs
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  have h := rightHalf s hs
  rw [splitZ s hne, riemannZeta_eq_inv_sub_add hne] at h
  exact add_left_cancel h

lemma answer (s : ℂ) (hs : 0 < s.re) (hne : s ≠ 1) : Z s = riemannZeta s := by
  rw [splitZ s hne, identity hs, riemannZeta_eq_inv_sub_add hne]

end ZetaIntegral

open ZetaIntegral Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_140292_c2.main := by
  refine ⟨fun s hs => ⟨(regular s hs).1, answer s hs⟩, riemannZeta_residue_one.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (show 0 < (1 : ℂ).re by simp)))] with s hne hs
  rw [answer s hs hne]
