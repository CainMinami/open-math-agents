import OMAStatements.S_mo_373137

/-! A compactly supported primitive of translated integrable pulses gives an explicit Sobolev counterexample. -/

noncomputable section
open MeasureTheory Set intervalIntegral Function
namespace OMA.S_mo_373137

def pulse (x : ℝ) : ℝ :=
  (Ioo (-1:ℝ) 1).indicator 1 x + (Ioo (0:ℝ) 1).indicator (fun y => y ^ (-1/4:ℝ)) x -
    (Ioo (-3:ℝ) (-2)).indicator 1 x

def grad (x : ℝ) := pulse x - pulse (x-4)
def u (x : ℝ) : ℝ := ∫ y in x-4..x, pulse y

lemma pulse_mem (p : ENNReal) (hp : p ≤ 2) : MemLp pulse p := by
  have h2 : MemLp (fun y : ℝ => y ^ (-1/4:ℝ)) 2 (volume.restrict (Ioo 0 1)) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine ((integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num : (-1:ℝ) < -1/2)).congr_fun
      (fun x hx => ?_) measurableSet_Ioo
    rw [← Real.rpow_mul_natCast hx.1.le]; norm_num
  have hc (a b : ℝ) : MemLp ((Ioo a b).indicator (1 : ℝ → ℝ)) p :=
    memLp_indicator_const p measurableSet_Ioo 1 (.inr measure_Ioo_lt_top.ne)
  exact ((hc _ _).add ((memLp_indicator_iff_restrict measurableSet_Ioo).2 (h2.mono_exponent hp))).sub (hc _ _)

lemma pulse_int : Integrable pulse := memLp_one_iff_integrable.1 (pulse_mem 1 one_le_two)
lemma pI {a b : ℝ} : IntervalIntegrable pulse volume a b := pulse_int.intervalIntegrable
lemma grad_int : Integrable grad := pulse_int.sub (pulse_int.comp_sub_right 4)
lemma grad_L2 : MemLp grad 2 :=
  (pulse_mem 2 le_rfl).sub ((pulse_mem 2 le_rfl).comp_measurePreserving (measurePreserving_sub_right _ 4))

lemma pulse_zero {x : ℝ} (hx : x ≤ -3 ∨ 1 ≤ x) : pulse x = 0 := by
  simp only [pulse, indicator_apply, Pi.one_apply]; grind

lemma grad_eq {x : ℝ} (h : -1 < x) (h' : x < 1) :
    grad x = 1 + (Ioo (0:ℝ) 1).indicator (fun y => y ^ (-1/4:ℝ)) x := by
  rw [grad, pulse_zero (x := x-4) (by grind)]
  simp [pulse, h, h', show x ∉ Ioo (-3:ℝ) (-2) by grind]

lemma increments (a b : ℝ) : u b - u a = ∫ y in a..b, grad y := by
  unfold grad u
  rw [integral_sub pI (pulse_int.comp_sub_right 4).intervalIntegrable, integral_comp_sub_right,
    integral_interval_sub_interval_comm pI pI pI, integral_symm a, integral_symm (a-4)]
  ring

lemma u_outside {x : ℝ} (hx : x ∉ Icc (-3:ℝ) 5) : u x = 0 := by
  refine integral_zero_ae (.of_forall fun y hy => pulse_zero ?_)
  rw [uIoc_of_le (by linarith)] at hy
  grind

lemma u_prim : u = fun x => ∫ y in (-4:ℝ)..x, grad y := funext fun x => by
  rw [← increments, u_outside (x := -4) (by norm_num), sub_zero]

lemma u_cont : Continuous u :=
  u_prim ▸ continuous_primitive (fun _ _ => grad_int.intervalIntegrable) _

lemma u_compact : HasCompactSupport u := .intro isCompact_Icc fun _ => u_outside

lemma u_mono : StrictMonoOn u (Ioo (-1) 1) := fun x hx y hy hxy => by
  rw [← sub_pos, increments]
  refine intervalIntegral_pos_of_pos_on grad_int.intervalIntegrable (fun z hz => ?_) hxy
  rw [grad_eq (hx.1.trans hz.1) (hz.2.trans hy.2)]
  exact add_pos_of_pos_of_nonneg one_pos (indicator_nonneg (fun y hy => Real.rpow_nonneg hy.1.le _) _)

lemma u_zero : u 0 = 0 := by
  have h : ∀ y ∈ Ioc (-4:ℝ) 0, pulse y = (Ioc (-1:ℝ) 0).indicator 1 y - (Ioo (-3:ℝ) (-2)).indicator 1 y := by
    intro y hy
    simp only [pulse, indicator_apply, Pi.one_apply]; grind
  rw [u, zero_sub, integral_of_le (by norm_num), setIntegral_congr_fun measurableSet_Ioc h,
    integral_sub ((integrable_const 1).indicator measurableSet_Ioc) ((integrable_const 1).indicator measurableSet_Ioo),
    integral_indicator_one measurableSet_Ioc, integral_indicator_one measurableSet_Ioo]
  norm_num [measureReal_restrict_apply, Ioc_inter_Ioc, inter_eq_left.2 (show Ioo (-3:ℝ) (-2) ⊆ Ioc (-4) 0 by grind)]

lemma u_weak : WeakDeriv u grad := fun φ hφ _ => by
  have hu : support u ⊆ Ioc (-4) 6 := support_subset_iff'.2 fun x hx => u_outside (by grind)
  have hg : support grad ⊆ Ioc (-4) 6 := support_subset_iff'.2 fun x hx => by
    rw [grad, pulse_zero (by grind), pulse_zero (by grind), sub_self]
  have hac : AbsolutelyContinuousOnInterval u (-4) 6 :=
    u_prim ▸ grad_int.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  rw [← integral_eq_integral_of_support_subset ((support_mul_subset_left ..).trans hu),
    ← integral_eq_integral_of_support_subset ((support_mul_subset_left ..).trans hg),
    hac.integral_mul_deriv_eq_deriv_mul hφ.contDiffOn.absolutelyContinuousOnInterval]
  simp [u_outside (x := 6) (by norm_num), u_outside (x := -4) (by norm_num)]
  refine integral_congr_ae ((grad_int.intervalIntegrable (a := -4) (b := 6)).ae_hasDerivAt_integral.mono fun x hx h => ?_)
  have d : HasDerivAt u (grad x) x := u_prim ▸ hx (uIoc_subset_uIcc h) _ left_mem_uIcc
  rw [d.deriv]

lemma blows (x : ℝ) (hx : x ∈ Ioo (-1/4:ℝ) 0) : Blows u grad 0 x := fun M => by
  obtain ⟨b, hb, hm⟩ : ∃ b, 0 < b ∧ M < b := ⟨|M|+1, by positivity, by linarith [le_abs_self M]⟩
  let δ := min (1/4 : ℝ) (b ^ (-4:ℝ))
  have hd : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hb _)
  have hd4 : δ ≤ 1/4 := min_le_left _ _
  have heq : slice u 0 x (δ-x) = Ico 0 δ := by
    ext y
    have h (a : -1 < y) (c : y < 1) : 0 ≤ u y ↔ 0 ≤ y := by
      simpa [u_zero] using u_mono.le_iff_le (a := 0) (by norm_num) ⟨a, c⟩
    simp [slice, Real.ball_eq_Ioo]
    grind
  have hlow : ∀ y ∈ Ioo 0 δ, b ≤ |grad y| := fun y hy => by
    have h1 : y < 1 := by linarith [hy.2]
    have := (Real.le_rpow_inv_iff_of_neg hb hy.1 (by norm_num : (-4:ℝ) < 0)).2 (hy.2.le.trans (min_le_right _ _))
    norm_num at this
    rw [grad_eq (by linarith [hy.1]) h1, indicator_of_mem (s := Ioo (0:ℝ) 1) ⟨hy.1, h1⟩]
    exact le_trans (by linarith) (le_abs_self _)
  have hh := setIntegral_ge_of_const_le_real measurableSet_Ioo (by simp) hlow grad_int.abs.integrableOn
  refine ⟨δ-x, by linarith [hx.2], ?_⟩
  rw [heq, integral_Ico_eq_integral_Ioo]
  simp [hd.le] at hh ⊢
  exact ⟨hd, (mul_lt_mul_of_pos_right hm hd).trans_le hh⟩

lemma full : ∃ (v g : ℝ → ℝ), HasCompactSupport v ∧ W12Bounded v g ∧
    W12Bounded (-v) (-g) ∧ Failure (BlowsBelow (-v) (-g)) ∧ Failure (Blows v g) := by
  have h2 : MemLp u 2 := u_cont.memLp_of_hasCompactSupport u_compact
  have h3 : MemLp u ⊤ := u_cont.memLp_of_hasCompactSupport u_compact
  have F (P : ℝ → ℝ → Prop) (h : ∀ x ∈ Ioo (-1/4:ℝ) 0, P 0 x) : Failure P := by
    refine ⟨h, fun a b ha hb E he => ?_⟩
    have hi : Ioo (-1/4:ℝ) 0 ⊆ E := fun x hx => he 0 ⟨ha,hb⟩ x (h x hx)
    refine ⟨((Measure.measure_Ioo_pos volume).2 (by norm_num)).trans_le (measure_mono hi), fun hd => ?_⟩
    obtain ⟨x, hc, hx⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (by norm_num : (-1/4:ℝ) < 0))
    exact hc (hi hx)
  refine ⟨u, grad, u_compact, ⟨h2, h3, grad_L2, u_weak⟩,
    ⟨h2.neg, h3.neg, grad_L2.neg, fun φ hφ hc => by simp [MeasureTheory.integral_neg, u_weak φ hφ hc]⟩,
    F _ fun x hx => ?_, F _ blows⟩
  simpa [BlowsBelow, Blows, slice] using blows x hx

end OMA.S_mo_373137
end

theorem OMA.solution : type_of% @OMA.S_mo_373137.main := OMA.S_mo_373137.full
