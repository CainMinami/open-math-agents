import OMAStatements.S_mo_481487_c2
import Mathlib

namespace MellinMin

open MeasureTheory Set Filter Topology OMA.S_mo_481487_c2

lemma norm_cpow_line {x : ℝ} (hx : 0 < x) (s : ℂ) : ‖(x : ℂ) ^ (s - 1)‖ = x ^ (s.re - 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp

lemma cpow_cont {S : Set ℝ} (hS : S ⊆ Ioi 0) (a : ℂ) : ContinuousOn (fun x : ℝ => (x : ℂ) ^ a) S := by
  intro x hx
  exact (Complex.continuousAt_ofReal_cpow_const x a (Or.inr (ne_of_gt (hS hx)))).continuousWithinAt

lemma near_int {ε : ℝ} {η : ℝ → ℝ} (h : Adm ε η) {s : ℂ} (hs : -ε ≤ s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * ((η x : ℂ) - 1)) (Ioc 0 1) := by
  have hS : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun x hx => hx.1
  refine Integrable.mono h.near ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (cpow_cont hS _).mul (ContinuousOn.sub ?_ continuousOn_const)
    exact Complex.continuous_ofReal.comp_continuousOn (h.cont.mono fun x hx => hx.1.le)
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul, norm_cpow_line hx.1, norm_mul, mul_comm]
    have e1 : ‖(η x : ℂ) - 1‖ = ‖1 - η x‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
    rw [e1, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le (-ε - 1))]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)

lemma far_int {ε : ℝ} {η : ℝ → ℝ} (h : Adm ε η) {s : ℂ} (hs : s.re ≤ 1) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * (η x : ℂ)) (Ioi 1) := by
  have hS : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  refine Integrable.mono (h.integrable.mono_set hS) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (cpow_cont hS _).mul ?_
    exact Complex.continuous_ofReal.comp_continuousOn (h.cont.mono fun x hx => mem_Ici.2 (le_of_lt (mem_Ioi.1 (hS hx))))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have hx0 : (0:ℝ) < x := hS hx
    rw [norm_mul, norm_cpow_line hx0, Complex.norm_real]
    have : x ^ (s.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hx) (by linarith)
    nlinarith [norm_nonneg (η x)]

lemma split_Ioi {f : ℝ → ℂ} (h1 : IntegrableOn f (Ioc 0 1)) (h2 : IntegrableOn f (Ioi 1)) :
    ∫ x in Ioi (0:ℝ), f x = (∫ x in Ioc (0:ℝ) 1, f x) + ∫ x in Ioi (1:ℝ), f x := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2

lemma ext_eq {ε : ℝ} {η : ℝ → ℝ} (h : Adm ε η) (hε : 0 < ε) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re ≤ 1) :
    mellinExt η s = mellin (fun x => (η x : ℂ)) s := by
  have hp : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_cpow' (by simpa using h0)
  have hi : ∫ x in Ioc (0:ℝ) 1, (x : ℂ) ^ (s - 1) = 1 / s := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl (by simpa using h0))]
    have : s ≠ 0 := by rintro rfl; simp at h0
    simp [Complex.zero_cpow this]
  have hn := near_int h (s := s) (by linarith)
  have e : ∀ x : ℝ, (x : ℂ) ^ (s - 1) * (η x : ℂ)
      = (x : ℂ) ^ (s - 1) * ((η x : ℂ) - 1) + (x : ℂ) ^ (s - 1) := fun x => by ring
  have hn' : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * (η x : ℂ)) (Ioc 0 1) := by
    simp_rw [e]; exact hn.add hp
  unfold mellin mellinExt
  simp_rw [smul_eq_mul]
  rw [split_Ioi hn' (far_int h h1)]
  congr 1
  rw [← hi, ← integral_add hn hp]
  exact integral_congr_ae (Eventually.of_forall fun x => (e x).symm)

lemma line {ε : ℝ} {η : ℝ → ℝ} (h : Adm ε η) (hε : 0 < ε) {s : ℂ} (hs : s.re = -ε) :
    MellinConvergent (fun x => (η x : ℂ) - 1) s ∧ mellinExt η s = mellin (fun x => (η x : ℂ) - 1) s := by
  have hlt : (s - 1).re < -1 := by simp [hs]; linarith
  have hp : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt hlt zero_lt_one
  have hi : ∫ x in Ioi (1:ℝ), (x : ℂ) ^ (s - 1) = - (1 / s) := by
    rw [integral_Ioi_cpow_of_lt hlt zero_lt_one]; simp [neg_div]
  have hn := near_int h (s := s) hs.ge
  have hf := far_int h (s := s) (by linarith)
  have e : ∀ x : ℝ, (x : ℂ) ^ (s - 1) * ((η x : ℂ) - 1)
      = (x : ℂ) ^ (s - 1) * (η x : ℂ) - (x : ℂ) ^ (s - 1) := fun x => by ring
  have hf' : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * ((η x : ℂ) - 1)) (Ioi 1) := by
    simp_rw [e]; exact hf.sub hp
  constructor
  · unfold MellinConvergent
    simp_rw [smul_eq_mul]
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact hn.union hf'
  · unfold mellin mellinExt
    simp_rw [smul_eq_mul]
    rw [split_Ioi hn hf', add_assoc]
    congr 1
    have : ∫ x in Ioi (1:ℝ), (x : ℂ) ^ (s - 1) * ((η x : ℂ) - 1)
        = (∫ x in Ioi (1:ℝ), (x : ℂ) ^ (s - 1) * (η x : ℂ)) - ∫ x in Ioi (1:ℝ), (x : ℂ) ^ (s - 1) := by
      rw [← integral_sub hf hp]
      exact integral_congr_ae (Eventually.of_forall fun x => e x)
    rw [this, hi]; ring

lemma arg_re (ε t : ℝ) : (-(ε : ℂ) + t * Complex.I).re = -ε := by simp

lemma line_cont {ε : ℝ} {η : ℝ → ℝ} (h : Adm ε η) (hε : 0 < ε) :
    Continuous (fun t : ℝ => mellin (fun x => (η x : ℂ) - 1) (-(ε : ℂ) + t * Complex.I)) := by
  have h0 := (line h hε (s := -(ε : ℂ)) (by simp)).1
  unfold mellin
  refine continuous_of_dominated (bound := fun x : ℝ => ‖(x : ℂ) ^ (-(ε:ℂ) - 1) • ((η x : ℂ) - 1)‖) ?_ ?_ h0.norm ?_
  · intro t
    exact (line h hε (arg_re ε t)).1.aestronglyMeasurable
  · intro t
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_smul, norm_smul, norm_cpow_line hx, norm_cpow_line hx]
    simp
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
    have hc : Continuous (fun t : ℝ => (x : ℂ) ^ (-(ε : ℂ) + t * Complex.I - 1)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hx0)
    exact hc.smul continuous_const

lemma rpow_dual {ε M : ℝ} (hε : 0 < ε)
    (h : (1 + ε) / ε - M * (((1 + ε) / ε) ^ (ε + 1) / (ε + 1)) ≤ 1) : (ε / (1 + ε)) ^ ε ≤ M := by
  set T := (1 + ε) / ε with hT
  have hT0 : 0 < T := by positivity
  have e1 : (ε / (1 + ε)) ^ ε = (T ^ ε)⁻¹ := by
    rw [← Real.inv_rpow hT0.le, hT, inv_div]
  rw [e1, inv_le_iff_one_le_mul₀ (by positivity)]
  rw [Real.rpow_add_one hT0.ne'] at h
  have h2 : T ^ ε * T / (ε + 1) = T ^ ε / ε := by rw [hT]; field_simp; ring
  rw [h2] at h
  have h3 : T - 1 = 1 / ε := by rw [hT]; field_simp; ring
  have h4 : 1 / ε ≤ M * T ^ ε / ε := by rw [← h3]; rw [mul_div_assoc]; linarith
  exact (div_le_div_iff_of_pos_right hε).1 h4

lemma lower {ε : ℝ} {η : ℝ → ℝ} (h : Adm ε η) (hε : 0 < ε) :
    ENNReal.ofReal (2 * Real.pi * (ε / (1 + ε)) ^ ε) ≤ J ε η := by
  by_cases hJ : J ε η = ⊤
  · simp [hJ]
  set f : ℝ → ℂ := fun x => (η x : ℂ) - 1
  have hJe : J ε η = ∫⁻ t : ℝ, ‖mellin f (-(ε : ℂ) + t * Complex.I)‖ₑ :=
    lintegral_congr fun t => by rw [(line h hε (arg_re ε t)).2]
  have hint : Integrable (fun t : ℝ => mellin f (-(ε : ℂ) + t * Complex.I)) :=
    ⟨(line_cont h hε).aestronglyMeasurable, by rw [hasFiniteIntegral_iff_enorm, ← hJe]; exact lt_top_iff_ne_top.2 hJ⟩
  set B : ℝ := ∫ t : ℝ, ‖mellin f (-(ε : ℂ) + t * Complex.I)‖ with hB
  have hJB : J ε η = ENNReal.ofReal B := by
    rw [hJe, hB, ofReal_integral_norm_eq_lintegral_enorm hint]
  have hB0 : 0 ≤ B := integral_nonneg fun t => norm_nonneg _
  have hpt : ∀ x : ℝ, 0 < x → 1 - B / (2 * Real.pi) * x ^ ε ≤ η x := by
    intro x hx
    have hc : ContinuousAt f x := by
      have : ContinuousAt η x := h.cont.continuousAt (Ici_mem_nhds hx)
      exact (Complex.continuous_ofReal.continuousAt.comp this).sub continuousAt_const
    have inv := mellinInv_mellin_eq (-ε) f hx (by simpa using (line h hε (s := -(ε : ℂ)) (by simp)).1)
      (by simpa [Complex.VerticalIntegrable] using hint) hc
    have hn : ‖f x‖ ≤ B / (2 * Real.pi) * x ^ ε := by
      rw [← inv, mellinInv, norm_smul]
      have : ‖∫ y : ℝ, (x : ℂ) ^ (-(((-ε : ℝ) : ℂ) + y * Complex.I)) • mellin f (((-ε : ℝ) : ℂ) + y * Complex.I)‖
          ≤ x ^ ε * B := by
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        rw [hB, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [norm_smul]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
        simp
      have hp : ‖(1 / (2 * Real.pi) : ℝ)‖ = 1 / (2 * Real.pi) := Real.norm_of_nonneg (by positivity)
      rw [hp]
      calc _ ≤ 1 / (2 * Real.pi) * (x ^ ε * B) := by gcongr
        _ = _ := by ring
    have : ‖f x‖ = |η x - 1| := by
      simp only [f]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [this] at hn
    linarith [(abs_le.1 hn).1]
  have hT0 : 0 < (1 + ε) / ε := by positivity
  have key : (ε / (1 + ε)) ^ ε ≤ B / (2 * Real.pi) := by
    refine rpow_dual hε ?_
    set M := B / (2 * Real.pi)
    set T := (1 + ε) / ε
    have hpi : IntervalIntegrable (fun x : ℝ => x ^ ε) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have i1 : ∫ x in (0:ℝ)..T, (1 - M * x ^ ε) = T - M * (T ^ (ε + 1) / (ε + 1)) := by
      rw [intervalIntegral.integral_sub (by simp) (hpi.const_mul M), intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow (by linarith : ε + 1 ≠ 0)]
    refine le_trans (le_of_eq i1.symm) (le_trans ?_ h.mass.le)
    rw [intervalIntegral.integral_of_le hT0.le]
    calc ∫ x in Ioc 0 T, (1 - M * x ^ ε) ≤ ∫ x in Ioc 0 T, η x := by
          refine setIntegral_mono_on ?_ (h.integrable.mono_set fun x hx => hx.1) measurableSet_Ioc
            fun x hx => hpt x hx.1
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le).1 ((by simp : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 T).sub (hpi.const_mul M))
      _ ≤ _ := setIntegral_mono_set h.integrable
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => h.nonneg x (le_of_lt hx)))
          (Eventually.of_forall fun x (hx : x ∈ Ioc 0 T) => hx.1)
  rw [hJB]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2 * Real.pi * (ε / (1 + ε)) ^ ε ≤ 2 * Real.pi * (B / (2 * Real.pi)) := by gcongr
    _ = B := by field_simp

/-- the explicit example with general cut-off `L` -/
lemma opt_small {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hxL : x ≤ (1 + 2 * ε) / (2 * ε)) :
    etaOpt ε x = 1 - (x / ((1 + 2 * ε) / (2 * ε))) ^ (2 * ε) := by
  have hL : 0 < (1 + 2 * ε) / (2 * ε) := by positivity
  refine max_eq_right (sub_nonneg.2 (Real.rpow_le_one (by positivity) ((div_le_one hL).2 hxL) (by positivity)))

lemma opt_big {ε x : ℝ} (hε : 0 < ε) (hxL : (1 + 2 * ε) / (2 * ε) ≤ x) : etaOpt ε x = 0 := by
  have hL : 0 < (1 + 2 * ε) / (2 * ε) := by positivity
  exact max_eq_left (sub_nonpos.2 (Real.one_le_rpow ((one_le_div hL).2 hxL) (by positivity)))

lemma opt_cont {ε : ℝ} (hε : 0 < ε) : Continuous (etaOpt ε) := by
  unfold etaOpt
  refine continuous_const.max (continuous_const.sub ?_)
  exact (continuous_id.div_const _).rpow_const fun x => Or.inr (by positivity)

lemma opt_adm {ε : ℝ} (hε : 0 < ε) : Adm ε (etaOpt ε) := by
  have hL : 0 < (1 + 2 * ε) / (2 * ε) := by positivity
  have hL1 : 1 ≤ (1 + 2 * ε) / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
  have i1 : IntegrableOn (etaOpt ε) (Ioc 0 ((1 + 2 * ε) / (2 * ε))) :=
    ((opt_cont hε).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have i2 : IntegrableOn (etaOpt ε) (Ioi ((1 + 2 * ε) / (2 * ε))) :=
    integrableOn_zero.congr_fun (fun x hx => (opt_big hε (le_of_lt hx)).symm) measurableSet_Ioi
  refine ⟨(opt_cont hε).continuousOn, fun x _ => le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · simp [etaOpt, Real.zero_rpow (by positivity : 2 * ε ≠ 0)]
  · rw [← Ioc_union_Ioi_eq_Ioi hL.le]; exact i1.union i2
  · rw [← Ioc_union_Ioi_eq_Ioi hL.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
      setIntegral_congr_fun measurableSet_Ioi (fun x hx => opt_big hε (le_of_lt hx)),
      setIntegral_congr_fun measurableSet_Ioc (fun x hx => opt_small hε hx.1.le hx.2),
      ← intervalIntegral.integral_of_le hL.le]
    have hpi : IntervalIntegrable (fun x : ℝ => x ^ (2 * ε)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegral.integral_comp_div (fun x : ℝ => 1 - x ^ (2 * ε)) hL.ne']
    rw [zero_div, div_self hL.ne', intervalIntegral.integral_sub (by simp) hpi,
      integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow (by positivity : 2 * ε + 1 ≠ 0)]
    field_simp; ring
  · have hpi : IntegrableOn (fun x : ℝ => x ^ (ε - 1)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine IntegrableOn.congr_fun (hpi.const_mul ((((1 + 2 * ε) / (2 * ε)) ^ (2 * ε))⁻¹)) (fun x hx => ?_) measurableSet_Ioc
    rw [opt_small hε hx.1.le (hx.2.trans hL1), Real.div_rpow hx.1.le hL.le]
    have : x ^ (ε - 1) = x ^ (2 * ε) * x ^ (-ε - 1) := by rw [← Real.rpow_add hx.1]; ring_nf
    rw [this]; ring

lemma opt_mellin {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ‖mellinExt (etaOpt ε) (-(ε : ℂ) + t * Complex.I)‖
      = (2 * ε / (1 + 2 * ε)) ^ ε * (2 * ε / (ε ^ 2 + t ^ 2)) := by
  have hL : 0 < (1 + 2 * ε) / (2 * ε) := by positivity
  have hre := arg_re ε t
  obtain ⟨hc, he⟩ := line (opt_adm hε) hε hre
  rw [he]
  set s : ℂ := -(ε : ℂ) + t * Complex.I with hs
  have hinv : (2 * ε / (1 + 2 * ε)) ^ ε = ((1 + 2 * ε) / (2 * ε)) ^ (-ε) := by
    rw [Real.rpow_neg hL.le, ← Real.inv_rpow hL.le, inv_div]
  rw [hinv]
  have hsmall : ∀ x ∈ Ioc 0 ((1 + 2 * ε) / (2 * ε)), (x : ℂ) ^ (s - 1) * ((etaOpt ε x : ℂ) - 1)
      = -((((1 + 2 * ε) / (2 * ε)) ^ (2 * ε) : ℝ) : ℂ)⁻¹ * (x : ℂ) ^ (s - 1 + (2 * ε : ℝ)) := by
    intro x hx
    rw [opt_small hε hx.1.le hx.2, Real.div_rpow hx.1.le hL.le,
      Complex.cpow_add _ _ (by exact_mod_cast hx.1.ne'), ← Complex.ofReal_cpow hx.1.le]
    push_cast; ring
  have hbig : ∀ x ∈ Ioi ((1 + 2 * ε) / (2 * ε)), (x : ℂ) ^ (s - 1) * ((etaOpt ε x : ℂ) - 1)
      = -(x : ℂ) ^ (s - 1) := by
    intro x hx
    rw [opt_big hε (le_of_lt hx)]; simp
  set L := (1 + 2 * ε) / (2 * ε) with hLd
  have hs0 : s ≠ 0 := by intro h; rw [h] at hre; simp at hre; linarith
  have hs2 : s + (2 * ε : ℝ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.add_re, hre] at this; simp at this; linarith
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hr : -1 < (s - 1 + (2 * ε : ℝ)).re := by simp [hre]; linarith
  have val : mellin (fun x => (etaOpt ε x : ℂ) - 1) s
      = (L : ℂ) ^ s * ((2 * ε : ℝ) / (s * (s + (2 * ε : ℝ)))) := by
    unfold mellin
    unfold MellinConvergent at hc
    simp_rw [smul_eq_mul] at hc ⊢
    rw [← Ioc_union_Ioi_eq_Ioi hL.le] at hc ⊢
    rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hc.mono_set subset_union_left) (hc.mono_set subset_union_right),
      setIntegral_congr_fun measurableSet_Ioc hsmall, setIntegral_congr_fun measurableSet_Ioi hbig,
      integral_const_mul, ← intervalIntegral.integral_of_le hL.le, integral_cpow (Or.inl hr),
      integral_neg, integral_Ioi_cpow_of_lt (by simp [hre]; linarith) hL]
    have e1 : s - 1 + (2 * ε : ℝ) + 1 = s + (2 * ε : ℝ) := by ring
    have e2 : s - 1 + 1 = s := by ring
    rw [e1, e2, Complex.ofReal_zero, Complex.zero_cpow hs2, Complex.cpow_add _ _ hLC, ← Complex.ofReal_cpow hL.le]
    have hP : ((L ^ (2 * ε) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hL _).ne'
    field_simp
    ring
  rw [val, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hL, hre]
  congr 1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  congr 1
  have : s * (s + (2 * ε : ℝ)) = ((-(ε ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    rw [hs]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [this, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]

lemma opt_J {ε : ℝ} (hε : 0 < ε) :
    J ε (etaOpt ε) = ENNReal.ofReal (2 * Real.pi * (2 * ε / (1 + 2 * ε)) ^ ε) := by
  have e : ∀ t : ℝ, 2 * ε / (ε ^ 2 + t ^ 2) = 2 / ε * (1 + (t / ε) ^ 2)⁻¹ := by
    intro t; field_simp
  have i0 : Integrable (fun t : ℝ => (2 * ε / (1 + 2 * ε)) ^ ε * (2 * ε / (ε ^ 2 + t ^ 2))) := by
    simp_rw [e]
    exact ((integrable_inv_one_add_sq.comp_div hε.ne').const_mul _).const_mul _
  have v : ∫ t : ℝ, (2 * ε / (1 + 2 * ε)) ^ ε * (2 * ε / (ε ^ 2 + t ^ 2)) =
      2 * Real.pi * (2 * ε / (1 + 2 * ε)) ^ ε := by
    simp_rw [e]
    rw [integral_const_mul, integral_const_mul,
      Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) ε, integral_univ_inv_one_add_sq, abs_of_pos hε]
    simp only [smul_eq_mul]
    field_simp
  unfold J
  rw [← v, ofReal_integral_eq_lintegral_ofReal i0 (Eventually.of_forall fun t => by positivity)]
  refine lintegral_congr fun t => ?_
  rw [← ofReal_norm, opt_mellin hε]

lemma rpow_self_lim : Tendsto (fun x : ℝ => x ^ x) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
  have := (Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.rpow_def_of_pos hx]; simp

lemma lim_c {c : ℝ} (hc : 0 < c) : Tendsto (fun ε : ℝ => (c * ε / (1 + c * ε)) ^ ε) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ => (c / (1 + c * ε)) ^ ε) (𝓝[>] 0) (𝓝 1) := by
    have a : ContinuousAt (fun ε : ℝ => (c / (1 + c * ε)) ^ ε) 0 := by
      refine ContinuousAt.rpow ?_ continuousAt_id (Or.inl (by simp [hc.ne']))
      exact continuousAt_const.div (by fun_prop) (by simp)
    have := a.tendsto
    simp at this
    exact this.mono_left nhdsWithin_le_nhds
  have := h1.mul rpow_self_lim
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  rw [← Real.mul_rpow (by positivity) hε.le]
  congr 1; ring

end MellinMin

open MellinMin Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_481487_c2.main := by
  refine ⟨fun ε hε η h => ⟨fun s h0 h1 => ext_eq h hε h0 h1, lower h hε⟩,
    fun ε hε => ⟨opt_adm hε, opt_J hε⟩, ?_⟩
  have l1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * Real.pi * (ε / (1 + ε)) ^ ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (2 * Real.pi))) := by
    have := ENNReal.tendsto_ofReal ((lim_c one_pos).const_mul (2 * Real.pi))
    simpa using this
  have l2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * Real.pi * (2 * ε / (1 + 2 * ε)) ^ ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (2 * Real.pi))) := by
    have := ENNReal.tendsto_ofReal ((lim_c two_pos).const_mul (2 * Real.pi))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 l2 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact le_iInf fun η => lower η.2 hε
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have := iInf_le (fun η : {η : ℝ → ℝ // OMA.S_mo_481487_c2.Adm ε η} => OMA.S_mo_481487_c2.J ε η.1)
      ⟨OMA.S_mo_481487_c2.etaOpt ε, opt_adm hε⟩
    exact this.trans (opt_J hε).le
