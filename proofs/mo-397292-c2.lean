import OMAStatements.S_mo_397292_c2

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace OMA.S_mo_397292_c2

private lemma crossing {u v : ℝ → ℝ} (cu : ContinuousOn u (Icc (0 : ℝ) 1)) (cv : ContinuousOn v (Icc (0 : ℝ) 1))
    (pu : ∀ x ∈ (Icc (0 : ℝ) 1), 0 < u x) (pv : ∀ x ∈ (Icc (0 : ℝ) 1), 0 < v x)
    (hu : (∫ x in (Icc (0 : ℝ) 1), u x ^ 2) = 1) (hv : (∫ x in (Icc (0 : ℝ) 1), v x ^ 2) = 1) :
    ∃ x ∈ (Icc (0 : ℝ) 1), v x = u x := by
  have cc : ContinuousOn (fun x => v x ^ 2 - u x ^ 2) (Icc (0 : ℝ) 1) := (cv.pow 2).sub (cu.pow 2)
  obtain ⟨a, ha, he⟩ := exists_eq_setAverage (isConnected_Icc zero_le_one) cc
    (cc.integrableOn_Icc (μ := volume)) (by simp) (by simp)
  have iu : Integrable (fun x => u x ^ 2) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (cu.pow 2).integrableOn_Icc (μ := volume)
  have iv : Integrable (fun x => v x ^ 2) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (cv.pow 2).integrableOn_Icc (μ := volume)
  rw [setAverage_eq, integral_sub iv iu, hu, hv, sub_self, smul_zero] at he
  exact ⟨a, ha, by nlinarith [pu a ha, pv a ha]⟩

private lemma estimate {V W u v : ℝ → ℝ} (gu : Ground V u) (gv : Ground W v)
    {δ m M : ℝ} (hd : 0 < δ) (hm : 0 < m)
    (lo : ∀ x ∈ (Icc (0 : ℝ) 1), m ≤ u x) (hi : ∀ x ∈ (Icc (0 : ℝ) 1), u x ≤ M)
    (close : ∀ x ∈ (Icc (0 : ℝ) 1), |V x - W x| < δ) :
    ∀ x ∈ (Icc (0 : ℝ) 1), ‖v x - u x‖ ≤ 2 * δ / m ^ 2 * M := by
  obtain ⟨cV, pu, hu, E, du, u0, u1, Du⟩ := gu
  obtain ⟨cW, pv, hv, F, dv, v0, v1, Dv⟩ := gv
  have cu : ContinuousOn u (Icc (0 : ℝ) 1) := fun x hx => (Du x hx).1.continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc (0 : ℝ) 1) := fun x hx => (Dv x hx).1.continuousAt.continuousWithinAt
  have iu : Integrable (fun x => u x ^ 2) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (cu.pow 2).integrableOn_Icc (μ := volume)
  have iv : Integrable (fun x => v x ^ 2) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (cv.pow 2).integrableOn_Icc (μ := volume)
  let w := fun x => dv x * u x - v x * du x
  let g := fun x => (W x - V x - (F - E)) * (u x * v x)
  have dw : ∀ x ∈ (Icc (0 : ℝ) 1), HasDerivAt w (g x) x := by
    intro x hx
    have e : g x = (((W x - F) * v x) * u x + dv x * du x) -
        (dv x * du x + v x * ((V x - E) * u x)) := by unfold g; ring
    rw [e]
    exact ((Dv x hx).2.mul (Du x hx).1).sub ((Dv x hx).1.mul (Du x hx).2)
  have w0 : w 0 = 0 := by simp [w, u0, v0]
  have w1 : w 1 = 0 := by simp [w, u1, v1]
  have cw : ContinuousOn w (Icc (0 : ℝ) 1) := fun x hx => (dw x hx).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hz⟩ := exists_hasDerivAt_eq_zero (f' := g) zero_lt_one cw
    (w0.trans w1.symm) (fun x hx => dw x (Ioo_subset_Icc_self hx))
  have ti : t ∈ (Icc (0 : ℝ) 1) := Ioo_subset_Icc_self ht
  have eq := (mul_eq_zero.mp hz).resolve_right (mul_pos (pu t ti) (pv t ti)).ne'
  have cg : ContinuousOn g (Icc (0 : ℝ) 1) := ((cW.sub cV).sub continuousOn_const).mul (cu.mul cv)
  have bound : ∀ x ∈ (Icc (0 : ℝ) 1), |w x| ≤ 2 * δ := by
    intro x hx
    have sub : Icc 0 x ⊆ (Icc (0 : ℝ) 1) := Icc_subset_Icc le_rfl hx.2
    have gx := cg.mono sub
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w) (f' := g)
      (a := 0) (b := x) (by rw [uIcc_of_le hx.1]; exact fun y hy => dw y (sub hy))
      (gx.intervalIntegrable_of_Icc hx.1)
    rw [intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc, w0, sub_zero] at ft
    let B := fun y => δ * (u y ^ 2 + v y ^ 2)
    have cb : ContinuousOn B (Icc (0 : ℝ) 1) := continuousOn_const.mul ((cu.pow 2).add (cv.pow 2))
    rw [← ft, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ y in Icc 0 x, ‖g y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Icc 0 x, B y := by
        apply setIntegral_mono_on gx.norm.integrableOn_Icc (cb.mono sub).integrableOn_Icc
          measurableSet_Icc
        intro y hy
        have yi := sub hy
        have k : |W y - V y - (F - E)| ≤ 2 * δ := by
          obtain ⟨a,b⟩ := abs_lt.mp (close y yi)
          obtain ⟨c,d⟩ := abs_lt.mp (close t ti)
          apply abs_le.mpr
          constructor <;> linarith
        dsimp [g, B]
        rw [abs_mul, abs_of_pos (mul_pos (pu y yi) (pv y yi))]
        calc
          _ ≤ 2 * δ * (u y * v y) := mul_le_mul_of_nonneg_right k
            (mul_pos (pu y yi) (pv y yi)).le
          _ ≤ _ := by nlinarith [mul_nonneg hd.le (sq_nonneg (u y - v y))]
      _ ≤ ∫ y in (Icc (0 : ℝ) 1), B y := setIntegral_mono_set cb.integrableOn_Icc
        (Eventually.of_forall (fun y => by change 0 ≤ δ * (u y ^ 2 + v y ^ 2); positivity))
        (Eventually.of_forall (fun _ h => sub h))
      _ = 2 * δ := by
        unfold B
        rw [integral_const_mul, integral_add iu iv, hu, hv]
        ring
  obtain ⟨a, ha, ea⟩ := crossing cu cv pu pv hu hv
  have dr : ∀ y ∈ (Icc (0 : ℝ) 1), HasDerivWithinAt (v / u) (w y / u y ^ 2) (Icc (0 : ℝ) 1) y :=
    fun y hy => ((Dv y hy).1.div (Du y hy).1 (pu y hy).ne').hasDerivWithinAt
  have br : ∀ y ∈ (Icc (0 : ℝ) 1), ‖w y / u y ^ 2‖ ≤ 2 * δ / m ^ 2 := by
    intro y hy
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (u y))]
    have hsq : m ^ 2 ≤ u y ^ 2 := pow_le_pow_left₀ hm.le (lo y hy) 2
    exact (div_le_div_of_nonneg_right (bound y hy) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
  intro x hx
  have r := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le dr br ha hx
  simp only [Pi.div_apply, ea, div_self (pu a ha).ne', Real.norm_eq_abs] at r
  have dx : |x - a| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, ha.2], by linarith [hx.2, ha.1]⟩
  have rr : |v x / u x - 1| ≤ 2 * δ / m ^ 2 :=
    r.trans (mul_le_of_le_one_right (by positivity) dx)
  have ex : v x - u x = (v x / u x - 1) * u x := by
    rw [sub_mul, div_mul_cancel₀ _ (pu x hx).ne', one_mul]
  rw [Real.norm_eq_abs, ex, abs_mul, abs_of_pos (pu x hx)]
  exact mul_le_mul rr (hi x hx) (pu x hx).le (by positivity)

end OMA.S_mo_397292_c2

open OMA.S_mo_397292_c2

theorem OMA.solution : type_of% @OMA.S_mo_397292_c2.main := by
  intro V W u v gu gv h
  obtain ⟨E, d, _, _, hd⟩ := gu.2.2.2
  have cu : ContinuousOn u (Icc 0 1) :=
    fun x hx => (hd x hx).1.continuousAt.continuousWithinAt
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) cu
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cu
  have pa := gu.2.1 a ha
  have pb := gu.2.1 b hb
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  obtain ⟨r, _, hr, hre⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  have rp := ENNReal.ofReal_pos.mp hr
  let δ := r * u a ^ 2 / (2 * u b)
  have dp : 0 < δ := by unfold δ; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ dp] with n hn
  rw [eLpNorm_exponent_top]
  refine le_trans (eLpNormEssSup_le_of_ae_bound (C := r) ?_) hre.le
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hh := estimate gu (gv n) dp pa (fun _ hy => hmin hy) (M := u b)
    (fun _ hy => hmax hy) (fun y hy => by simpa only [Real.dist_eq] using hn y hy) x hx
  refine hh.trans (le_of_eq ?_)
  unfold δ
  field_simp
