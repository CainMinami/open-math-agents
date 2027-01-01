import OMAStatements.S_mo_330387_c2
open OMA.S_mo_330387_c2 MeasureTheory Filter Set
open scoped Topology ContDiff Manifold Laplacian Interval
noncomputable section
namespace Example330387

def cut : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

lemma cut_one {x : ℝ} (hx : |x| ≤ 2) : cut x = 1 :=
  cut.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.norm_eq_abs, cut] using hx)

def wave (g : ℝ → ℝ) (t : ℝ) := cut t * (1 + t * (2 + g t⁻¹))
def liftK (f : ℝ → ℝ) : Kernel := fun t _ _ => f t

lemma wave_cont {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hb : ∀ x, |g x| ≤ 1) :
    Continuous (wave g) := by
  refine cut.continuous.mul (continuous_const.add (continuous_iff_continuousAt.mpr ?_))
  intro t
  by_cases ht : t = 0
  · subst t
    change Tendsto (fun u : ℝ => u * (2 + g u⁻¹)) (𝓝 0) (𝓝 (0 * (2 + g (0 : ℝ)⁻¹)))
    rw [zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun u : ℝ => |u| * 3) (fun u => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_add_le _ _).trans (by have := hb u⁻¹; norm_num; linarith)
    · simpa using (continuousAt_id.abs.mul_const (3 : ℝ) (x := (0 : ℝ))).tendsto
  · exact continuousAt_id.mul (continuousAt_const.add
      (hg.continuous.continuousAt.comp (continuousAt_id.inv₀ ht)))

lemma reg {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    (hd : ∀ t : ℝ, 0 < t → ContDiffAt ℝ ∞ f t) : regular (liftK f) := by
  constructor
  · intro p hp
    exact ((hd p.1 hp).comp p contDiffAt_fst).contDiffWithinAt
  · unfold vol
    exact ((hc.integrable_of_hasCompactSupport hs).restrict).comp_fst _

lemma wave_der {g : ℝ → ℝ} {t d : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hd : HasDerivAt g d t⁻¹) :
    deriv (wave g) t = 2 + g t⁻¹ - d * t⁻¹ := by
  have h : wave g =ᶠ[𝓝 t] fun x => 1 + x * (2 + g x⁻¹) := by
    filter_upwards [Ioo_mem_nhds ht.1 (show t < 2 from by linarith [ht.2])] with x hx
    simp [wave, cut_one (show |x| ≤ 2 by rw [abs_of_pos hx.1]; exact hx.2.le)]
  rw [h.deriv_eq]
  have he := ((hasDerivAt_id' t).mul ((hd.comp t ((hasDerivAt_id' t).inv ht.1.ne')).const_add 2)).const_add 1
  convert he.deriv using 1
  · rfl
  · have := ht.1.ne'
    simp only [Function.comp_apply]
    field_simp
    ring

lemma bad :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, |g x| ≤ 1) ∧
      ¬ IntervalIntegrable (deriv (wave g)) volume 0 1 := by
  by_contra! h
  have hs := h Real.sin Real.contDiff_sin Real.abs_sin_le_one
  have hc := h Real.cos Real.contDiff_cos Real.abs_cos_le_one
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 := by
    refine ((hs.norm.add hc.norm).add (intervalIntegrable_const (c := (6 : ℝ)))).mono_fun'
      (by fun_prop) ?_
    apply (ae_restrict_iff' measurableSet_uIoc).2
    filter_upwards with t ht
    rw [uIoc_of_le zero_le_one] at ht
    simp only [Real.norm_eq_abs, wave_der ht (Real.hasDerivAt_sin _),
      wave_der ht (Real.hasDerivAt_cos _)]
    let s := Real.sin t⁻¹
    let c := Real.cos t⁻¹
    let a := 2 + s - c * t⁻¹
    let b := 2 + c - -s * t⁻¹
    have he : t⁻¹ = -a * c + b * s + 2 * c - 2 * s := by
      dsimp [a, b, s, c]
      linear_combination -t⁻¹ * Real.sin_sq_add_cos_sq t⁻¹
    have h1 : |c| ≤ 1 := Real.abs_cos_le_one _
    have h2 : |s| ≤ 1 := Real.abs_sin_le_one _
    have ha : -a * c ≤ |a| := (le_abs_self _).trans (by
      rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) h1)
    have hb : b * s ≤ |b| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2)
    change |t⁻¹| ≤ |a| + |b| + 6
    rw [abs_of_pos (inv_pos.mpr ht.1)]
    linarith [le_abs_self c, neg_le_abs s]
  simp [intervalIntegrable_inv_iff] at hi

end Example330387

open Example330387

theorem OMA.solution : type_of% @OMA.S_mo_330387_c2.main := by
  obtain ⟨g, hg, hb, hbad⟩ := bad
  have hc := wave_cont hg hb
  have h0 : wave g 0 = 1 := by simp [wave, cut_one (x := 0) (by norm_num)]
  have h1 : cut 1 = 1 := cut_one (by norm_num)
  have hder : HasDerivAt (fun u => conv (liftK (wave g)) (liftK cut) u 0 0) (wave g 1) 1 := by
    refine (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 1)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)] with u hu
    have he : (∫ s in (0 : ℝ)..u, wave g (u - s)) = ∫ s in (0 : ℝ)..u, wave g s := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    refine Eq.trans (intervalIntegral.integral_congr ?_) he
    intro s hs
    rw [uIcc_of_le hu.1.le] at hs
    have hs' := cut_one (show |s| ≤ 2 by rw [abs_of_nonneg hs.1]; exact hs.2.trans hu.2.le)
    simp [integrand, liftK, vol, hs']
  have hn : ¬ IntervalIntegrable (integrand (heat (liftK (wave g))) (liftK cut) 1 0 0)
      volume 0 1 := by
    intro h
    apply hbad
    have hi : IntervalIntegrable (fun s => deriv (wave g) (1 - s)) volume 0 1 := by
      refine IntervalIntegrable.congr ?_ h
      intro s hs
      rw [uIoc_of_le zero_le_one] at hs
      have hs' := cut_one (show |s| ≤ 2 by rw [abs_of_pos hs.1]; linarith [hs.2])
      simp [integrand, heat, liftK, vol, hs']
    simpa using (hi.comp_sub_left 1).symm
  refine ⟨by infer_instance, by infer_instance, liftK (wave g), liftK cut,
    reg hc (cut.hasCompactSupport.mul_right (f' := fun t => 1 + t * (2 + g t⁻¹))) ?_,
    reg cut.continuous cut.hasCompactSupport (fun _ _ => cut.contDiffAt), ?_, ?_,
    1, 0, 0, zero_lt_one, hder.differentiableAt, hn, ?_⟩
  · intro t ht
    exact cut.contDiffAt.mul (contDiffAt_const.add (contDiffAt_id.mul
      (contDiffAt_const.add (hg.contDiffAt.comp t (contDiffAt_id.inv ht.ne')))))
  · intro x φ _
    have hx : x = 0 := Subsingleton.elim _ _
    simpa [liftK, vol, hx, h0] using
      ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul_const (φ 0)
  · intro t _ x y
    have he : integrand (liftK (wave g)) (liftK cut) t x y = fun s => wave g (t - s) * cut s := by
      funext s
      simp [integrand, liftK, vol]
    rw [he]
    exact ((hc.comp ((continuous_const (y := t)).sub continuous_id)).mul cut.continuous).intervalIntegrable _ _
  · have hz : conv (heat (liftK (wave g))) (liftK cut) 1 0 0 = 0 :=
      intervalIntegral.integral_undef hn
    have hl : (Δ (fun w => conv (liftK (wave g)) (liftK cut) 1 w 0)) 0 = 0 := by
      change (Δ (fun _ : M => conv (liftK (wave g)) (liftK cut) 1 0 0)) 0 = 0
      simp
    rw [hz, heat, hder.deriv, hl]
    simp only [liftK, wave, h1, inv_one, one_mul, sub_zero, add_zero]
    linarith [(abs_le.mp (hb 1)).1]
