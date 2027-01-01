import OMAStatements.S_mo_324440_c2

open MeasureTheory Set Filter Topology intervalIntegral
open OMA.S_mo_324440_c2

namespace Dilation

noncomputable def stretch (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := a⁻¹ * f (x / a)

variable {a r : ℝ} {f : ℝ → ℝ}

lemma pieces (ha : 0 < a) (h : Piecewise f) : Piecewise (stretch a f) := by
  obtain ⟨⟨s, hs, hc⟩, hl⟩ := h
  have hd : Continuous (fun x : ℝ => x / a) := continuous_id.div_const a
  have hi : StrictMono (fun x : ℝ => x / a) :=
    fun _ _ hxy => div_lt_div_of_pos_right hxy ha
  constructor
  · refine ⟨(fun x => x / a) ⁻¹' s, hs.preimage hi.injective.injOn, ?_⟩
    intro x hx
    exact continuousAt_const.mul ((hc (x / a) hx).comp (f := fun u => u / a) hd.continuousAt)
  intro x
  obtain ⟨⟨l, h₁⟩, m, h₂⟩ := hl (x / a)
  constructor
  · have ht : Tendsto (fun u => u / a) (𝓝[<] x) (𝓝[<] (x / a)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt.continuousWithinAt, ?_⟩
      exact (eventually_mem_nhdsWithin).mono fun _ hu => hi hu
    exact ⟨a⁻¹ * l, tendsto_const_nhds.mul (h₁.comp ht)⟩
  · have ht : Tendsto (fun u => u / a) (𝓝[>] x) (𝓝[>] (x / a)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt.continuousWithinAt, ?_⟩
      exact (eventually_mem_nhdsWithin).mono fun _ hu => hi hu
    exact ⟨a⁻¹ * m, tendsto_const_nhds.mul (h₂.comp ht)⟩

lemma scaleInt (ha : 0 < a) (g : ℝ → ℝ) (b c : ℝ) :
    (∫ x in a*b..a*c, stretch a g x) = ∫ x in b..c, g x := by
  unfold stretch
  rw [intervalIntegral.integral_const_mul, integral_comp_div g ha.ne', smul_eq_mul,
    mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ ha.ne', inv_mul_cancel_left₀ ha.ne']

lemma valid (ha : 0 < a) (har : a*r < 1) (h : Density f r) :
    Density (stretch a f) (a*r) where
  pos := mul_pos ha h.pos
  small := har
  outside x hx := by
    have hx' : r ≤ |x / a| := by
      rw [abs_div, abs_of_pos ha, le_div_iff₀ ha, mul_comm]
      exact hx
    simp [stretch, h.outside _ hx']
  piecewise := pieces ha h.piecewise
  even x := by simp [stretch, neg_div, h.even]
  nonneg x := mul_nonneg (inv_nonneg.mpr ha.le) (h.nonneg _)
  integrable := (h.integrable.comp_div ha.ne').const_mul _
  mass := by rw [← mul_neg, scaleInt ha, h.mass]

lemma tailBound (h : Density f r) : BddAbove (tail f r) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  let g := fun x => f x * Real.cos (2 * Real.pi * t * x)
  have hle (x : ℝ) : |g x| ≤ f x := by
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (h.nonneg x)]
    exact mul_le_of_le_one_right (h.nonneg x) (Real.abs_cos_le_one _)
  have hgi : Integrable g := by
    have hc : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * t * x)) := by fun_prop
    exact h.integrable.mono' (h.integrable.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hle x)
  have hr : -r ≤ r := by linarith [h.pos]
  change |∫ x in -r..r, g x| ≤ 1
  apply abs_le.mpr
  constructor
  · have hl := intervalIntegral.integral_mono_on hr hgi.neg.intervalIntegrable
      h.integrable.intervalIntegrable (fun x _ => (neg_le_abs (g x)).trans (hle x))
    simp only [Pi.neg_apply, intervalIntegral.integral_neg, h.mass] at hl
    linarith
  · exact (intervalIntegral.integral_mono_on hr hgi.intervalIntegrable
      h.integrable.intervalIntegrable (fun x _ => (le_abs_self _).trans (hle x))).trans_eq h.mass

lemma tailSub (ha : 1 < a) (f : ℝ → ℝ) (r : ℝ) :
    tail (stretch a f) (a*r) ⊆ tail f r := by
  have hp : 0 < a := by linarith
  rintro _ ⟨t, ht, rfl⟩
  change 1 ≤ |t| at ht
  refine ⟨a*t, show 1 ≤ |a*t| by
    rw [abs_mul, abs_of_pos hp]
    exact one_le_mul_of_one_le_of_one_le ha.le ht, ?_⟩
  dsimp only
  apply congrArg abs
  unfold OMA.S_mo_324440_c2.fourier
  rw [← mul_neg, ← scaleInt hp (fun x => f x * Real.cos (2 * Real.pi * (a*t) * x)) (-r) r]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [stretch]
  rw [show 2 * Real.pi * (a*t) * (x/a) = 2 * Real.pi * t * x by field_simp]
  ring

noncomputable def core (f : ℝ → ℝ) (r : ℝ) :=
  ∫ x in -r..r, (cdf f r x)^2

lemma scaleCore (ha : 0 < a) (f : ℝ → ℝ) (r : ℝ) :
    core (stretch a f) (a*r) = a * core f r := by
  have eq (x : ℝ) : cdf (stretch a f) (a*r) x = cdf f r (x/a) := by
    unfold cdf
    rw [← mul_neg, ← scaleInt ha f (-r) (x/a), mul_div_cancel₀ _ ha.ne']
  unfold core
  simp only [eq]
  rw [intervalIntegral.integral_comp_div (fun x => (cdf f r x)^2) ha.ne',
    neg_div, mul_div_cancel_left₀ _ ha.ne', smul_eq_mul]

lemma energyEq (h : Density f r) : energy f r = core f r + (1-r) := by
  have hc : Continuous (cdf f r) := h.integrable.continuous_primitive _
  have hi := (show Continuous (fun x => cdf f r x ^ 2) from hc.pow 2).intervalIntegrable (μ := volume)
  have hl : (∫ x in (-1 : ℝ)..-r, (cdf f r x)^2) = 0 := by
    have he : EqOn (fun x => (cdf f r x)^2) (fun _ => (0 : ℝ)) (uIcc (-1) (-r)) := by
      rw [uIcc_of_le (neg_le_neg h.small.le)]
      intro x hx
      have hz : EqOn f (fun _ => (0 : ℝ)) (uIcc (-r) x) := by
        rw [uIcc_comm, uIcc_of_le hx.2]
        intro y hy
        exact h.outside y (le_trans (by linarith [hy.2] : r ≤ -y) (neg_le_abs _))
      simp [cdf, intervalIntegral.integral_congr hz]
    rw [intervalIntegral.integral_congr he]
    simp
  have hr : (∫ x in r..1, (cdf f r x)^2) = 1-r := by
    have he : EqOn (fun x => (cdf f r x)^2) (fun _ => (1 : ℝ)) (uIcc r 1) := by
      rw [uIcc_of_le h.small.le]
      intro x hx
      have hz : EqOn f (fun _ => (0 : ℝ)) (uIcc r x) := by
        rw [uIcc_of_le hx.1]
        intro y hy
        exact h.outside y (hy.1.trans (le_abs_self _))
      dsimp only [cdf]
      rw [← integral_add_adjacent_intervals (b := r) h.integrable.intervalIntegrable
        h.integrable.intervalIntegrable, h.mass, intervalIntegral.integral_congr hz]
      simp
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const]
    simp
  unfold energy core
  rw [← integral_add_adjacent_intervals (hi (-1) r) (hi r 1),
    ← integral_add_adjacent_intervals (hi (-1) (-r)) (hi (-r) r), hl, hr, zero_add]

lemma coreLt (h : Density f r) : core f r < r := by
  have hp := h.pos
  have hc : Continuous (cdf f r) := h.integrable.continuous_primitive _
  have he (x : ℝ) : cdf f r x + (∫ y in x..r, f y) = 1 := by
    unfold cdf
    rw [integral_add_adjacent_intervals h.integrable.intervalIntegrable
      h.integrable.intervalIntegrable, h.mass]
  have hs (x : ℝ) : cdf f r x + cdf f r (-x) = 1 := by
    have ht := intervalIntegral.integral_comp_neg (a := x) (b := r) f
    simp only [h.even] at ht
    exact (congrArg (cdf f r x + ·) ht.symm).trans (he x)
  have hz : cdf f r 0 = 1/2 := by
    have := hs 0
    rw [neg_zero] at this
    linarith
  have hv := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := -r) (b := r) (by linarith) (hc.pow 2).continuousOn hc.continuousOn
    (by
      intro x hx
      have h₁ : 0 ≤ cdf f r x :=
        intervalIntegral.integral_nonneg hx.1.le (fun y _ => h.nonneg y)
      have h₂ := intervalIntegral.integral_nonneg (μ := volume) (f := f) hx.2 (fun y _ => h.nonneg y)
      change cdf f r x ^ 2 ≤ cdf f r x
      nlinarith [he x])
    ⟨0, ⟨by linarith, hp.le⟩, by change cdf f r 0 ^ 2 < cdf f r 0; rw [hz]; norm_num⟩
  have hi := intervalIntegral.integral_comp_neg (a := -r) (b := r) (cdf f r)
  rw [neg_neg] at hi
  have hh := intervalIntegral.integral_add (hc.intervalIntegrable (-r) r)
    ((hc.comp continuous_neg).intervalIntegrable (-r) r) (μ := volume)
  simp only [Function.comp_apply, hs, hi, intervalIntegral.integral_const, smul_eq_mul] at hh
  unfold core
  change (∫ x in -r..r, (cdf f r x)^2) < ∫ x in -r..r, cdf f r x at hv
  linarith

end Dilation

open Dilation

theorem OMA.solution : type_of% @OMA.S_mo_324440_c2.main := by
  rintro ⟨f, r, ⟨h, ht⟩, hmin⟩
  have hp := h.pos
  obtain ⟨a, ha, ha'⟩ := exists_between (show 1 < 1/r by
    rw [lt_div_iff₀ hp, one_mul]; exact h.small)
  have hap : 0 < a := by linarith
  have hg := valid hap ((lt_div_iff₀ hp).mp ha') h
  have hs := tailSub ha f r
  have hn : (tail (stretch a f) (a*r)).Nonempty :=
    ⟨_, 1, show (1 : ℝ) ≤ |1| by simp, rfl⟩
  have hm := csSup_le_csSup (tailBound h) hn hs
  have hle := hmin _ _ ⟨hg, hm.trans_lt ht⟩
  have hlt : energy (stretch a f) (a*r) < energy f r := by
    rw [energyEq hg, energyEq h, scaleCore hap]
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr (coreLt h))]
  have hnn : 0 ≤ energy (stretch a f) (a*r) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  unfold objective at hle
  exact (not_lt_of_ge hle) (lt_of_le_of_lt
    (div_le_div_of_nonneg_left hnn (sub_pos.mpr ht) (sub_le_sub_left hm 1))
    (div_lt_div_of_pos_right hlt (sub_pos.mpr ht)))
