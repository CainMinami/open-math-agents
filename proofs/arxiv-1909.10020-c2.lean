import OMAStatements.S_arxiv_1909_10020_c2
import Mathlib

namespace CritWave
open OMA.S_arxiv_1909_10020_c2 Filter MeasureTheory

/-- Averages over windows of length `1/l`: a smooth speed close to `c`. -/
lemma smooth {lower upper α H l : ℝ} {c : ℝ → ℝ} (hα : 0 < α) (hH : 0 < H)
    (hl : 0 < l) (hc : Admissible lower upper α H c) :
    ∃ g g' : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt g (g' t) t) ∧ (∀ t, 0 ≤ t → lower ≤ g t ∧ g t ≤ upper) ∧
      (∀ t, 0 ≤ t → |g t - c t| ≤ H * l ^ (-α)) ∧ (∀ t, 0 ≤ t → |g' t| ≤ H * l ^ (1 - α)) := by
  obtain ⟨hb, hh⟩ := hc
  set d : ℝ → ℝ := fun t => c (max t 0) with hd
  have hdh : ∀ s t, |d s - d t| ≤ H * |s - t| ^ α := fun s t => by
    refine (hh _ _ (le_max_right _ _) (le_max_right _ _)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (abs_max_sub_max_le_abs s t 0) hα.le) hH.le
  have hdc : Continuous d := by
    rw [Metric.continuous_iff]
    intro b ε hε
    have h1 : Tendsto (fun x : ℝ => H * |x - b| ^ α) (nhds b) (nhds 0) := by
      have : ContinuousAt (fun x : ℝ => H * |x - b| ^ α) b :=
        continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hα.le))
      have h2 := this.tendsto
      simpa [Real.zero_rpow hα.ne'] using h2
    obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hε))
    exact ⟨η, hη, fun a ha => by rw [Real.dist_eq]; exact (hdh a b).trans_lt (h3 ha)⟩
  have hdi : ∀ a b, IntervalIntegrable d volume a b := fun a b => hdc.intervalIntegrable a b
  have hde : ∀ t, 0 ≤ t → d t = c t := fun t ht => by simp [hd, ht]
  have hε : 0 < l⁻¹ := inv_pos.2 hl
  have hle : ∀ t : ℝ, t ≤ t + l⁻¹ := fun t => by linarith
  have hpow : ∀ x : ℝ, |x| ≤ l⁻¹ → H * |x| ^ α ≤ H * l ^ (-α) := fun x hx => by
    rw [Real.rpow_neg hl.le, ← Real.inv_rpow hl.le]; gcongr
  refine ⟨fun t => l * ∫ s in t..(t + l⁻¹), d s, fun t => l * (d (t + l⁻¹) - d t), ?_, ?_, ?_, ?_⟩
  · intro t _
    have h1 : (fun t => l * ∫ s in t..(t + l⁻¹), d s) =
        fun t => l * ((∫ s in (0 : ℝ)..(t + l⁻¹), d s) - ∫ s in (0 : ℝ)..t, d s) := by
      funext t; rw [intervalIntegral.integral_interval_sub_left (hdi _ _) (hdi _ _)]
    rw [h1]
    have h2 : ∀ x, HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, d s) (d x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hdi _ _)
        (hdc.stronglyMeasurableAtFilter _ _) hdc.continuousAt
    exact ((HasDerivAt.comp_add_const t l⁻¹ (h2 (t + l⁻¹))).sub (h2 t)).const_mul l
  · intro t ht
    have h1 : ∫ _ in t..(t + l⁻¹), lower ≤ ∫ s in t..(t + l⁻¹), d s :=
      intervalIntegral.integral_mono_on (hle t) (by simp) (hdi _ _) fun s _ => (hb _ (le_max_right _ _)).1
    have h2 : ∫ s in t..(t + l⁻¹), d s ≤ ∫ _ in t..(t + l⁻¹), upper :=
      intervalIntegral.integral_mono_on (hle t) (hdi _ _) (by simp) fun s _ => (hb _ (le_max_right _ _)).2
    simp at h1 h2
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hl.le
      rwa [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul] at this
    · have := mul_le_mul_of_nonneg_left h2 hl.le
      rwa [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul] at this
  · intro t ht
    have h1 : (l * ∫ s in t..(t + l⁻¹), d s) - c t = l * ∫ s in t..(t + l⁻¹), (d s - d t) := by
      rw [intervalIntegral.integral_sub (hdi _ _) (by simp), hde t ht]
      simp; field_simp
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t) (b := t + l⁻¹) (f := fun s => d s - d t) (C := H * l ^ (-α)) (fun s hs => by
        rw [Set.uIoc_of_le (hle t)] at hs
        refine (hdh s t).trans (hpow _ ?_)
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
    rw [show t + l⁻¹ - t = l⁻¹ by ring, abs_of_pos hε, Real.norm_eq_abs] at h2
    rw [h1, abs_mul, abs_of_pos hl]
    calc l * _ ≤ l * (H * l ^ (-α) * l⁻¹) := by gcongr
      _ = _ := by field_simp
  · intro t ht
    rw [abs_mul, abs_of_pos hl]
    have h2 : |d (t + l⁻¹) - d t| ≤ H * l ^ (-α) := by
      refine (hdh _ _).trans (hpow _ ?_)
      rw [show t + l⁻¹ - t = l⁻¹ by ring, abs_of_pos hε]
    calc l * _ ≤ l * (H * l ^ (-α)) := by gcongr
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hl, Real.rpow_one]; ring

/-- The approximated energy estimate for one mode. -/
lemma mode {lower upper α H l D : ℝ} {c u v : ℝ → ℝ} (hlo : 0 < lower) (hα : 0 < α) (hH : 0 < H)
    (hl : 1 ≤ l) (hD : 0 ≤ D) (hc : Admissible lower upper α H c)
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (v t) (Set.Ici 0) t)
    (hv : ∀ t, 0 ≤ t → HasDerivWithinAt v (-(D * v t) - c t * l ^ 2 * u t) (Set.Ici 0) t)
    (t : ℝ) (ht : 0 ≤ t) :
    (1 + l) ^ 2 * u t ^ 2 + v t ^ 2 ≤ (4 / lower + 1) * (upper + 1) *
      ((1 + l) ^ 2 * u 0 ^ 2 + v 0 ^ 2) * Real.exp (rate lower H * t * l ^ (1 - α)) := by
  have hl0 : 0 < l := by linarith
  obtain ⟨g, g', hg, hgb, hg1, hg2⟩ := smooth hα hH hl0 hc
  set P := l ^ (1 - α) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hl0 _
  have hPl : l * l ^ (-α) = P := by rw [hP, sub_eq_add_neg, Real.rpow_add hl0, Real.rpow_one]
  set M := rate lower H * P with hM
  set F : ℝ → ℝ := fun t => v t ^ 2 + l ^ 2 * g t * u t ^ 2 with hF
  set F' : ℝ → ℝ := fun t => 2 * v t * (-(D * v t) - c t * l ^ 2 * u t) +
    (l ^ 2 * g' t * u t ^ 2 + l ^ 2 * g t * (2 * u t * v t)) with hF'
  have hder : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Set.Ici 0) t := fun t ht => by
    have h1 := (hv t ht).pow 2
    have h2 := (((hg t ht).hasDerivWithinAt (s := Set.Ici 0)).const_mul (l ^ 2)).mul ((hu t ht).pow 2)
    refine (h1.add h2).congr_deriv ?_
    simp [hF']
  have hbound : ∀ t, 0 ≤ t → F' t ≤ M * F t := fun t ht => by
    have g1 := (hgb t ht).1
    have hs : 0 < Real.sqrt lower := Real.sqrt_pos.2 hlo
    have hs2 : Real.sqrt lower ^ 2 = lower := Real.sq_sqrt hlo.le
    have e1 : F' t = -(2 * D * v t ^ 2) + 2 * l * (l * (g t - c t)) * (u t * v t) + l ^ 2 * g' t * u t ^ 2 := by
      simp only [hF']; ring
    have b1 : l ^ 2 * g' t * u t ^ 2 ≤ (H * P) * (1 / lower) * F t := by
      have h1 : g' t ≤ H * P := (le_abs_self _).trans (hg2 t ht)
      have h2 : l ^ 2 * u t ^ 2 * lower ≤ F t := by
        simp only [hF]; nlinarith [sq_nonneg (v t), mul_nonneg (sq_nonneg l) (sq_nonneg (u t))]
      have h3 : l ^ 2 * u t ^ 2 ≤ 1 / lower * F t := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hlo]; exact h2
      calc l ^ 2 * g' t * u t ^ 2 = g' t * (l ^ 2 * u t ^ 2) := by ring
        _ ≤ (H * P) * (l ^ 2 * u t ^ 2) := by gcongr
        _ ≤ (H * P) * (1 / lower * F t) := by gcongr
        _ = _ := by ring
    have b2 : 2 * l * (l * (g t - c t)) * (u t * v t) ≤ (H * P) * (1 / Real.sqrt lower) * F t := by
      have h1 : |l * (g t - c t)| ≤ H * P := by
        rw [abs_mul, abs_of_pos hl0, ← hPl]
        calc l * _ ≤ l * (H * l ^ (-α)) := by gcongr; exact hg1 t ht
          _ = _ := by ring
      have h2 : 2 * l * |u t * v t| ≤ 1 / Real.sqrt lower * F t := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs, abs_mul]
        have : 2 * (Real.sqrt lower * l * |u t|) * |v t| ≤ (Real.sqrt lower * l * |u t|) ^ 2 + |v t| ^ 2 :=
          two_mul_le_add_sq _ _
        have h3 : (Real.sqrt lower * l * |u t|) ^ 2 + |v t| ^ 2 ≤ F t := by
          simp only [hF]; rw [mul_pow, mul_pow, hs2, sq_abs, sq_abs]
          nlinarith [mul_nonneg (sq_nonneg l) (sq_nonneg (u t))]
        calc 2 * l * (|u t| * |v t|) * Real.sqrt lower = 2 * (Real.sqrt lower * l * |u t|) * |v t| := by ring
          _ ≤ _ := this.trans h3
      calc 2 * l * (l * (g t - c t)) * (u t * v t) ≤ |2 * l * (l * (g t - c t)) * (u t * v t)| := le_abs_self _
        _ = |l * (g t - c t)| * (2 * l * |u t * v t|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * l)]; ring
        _ ≤ (H * P) * (1 / Real.sqrt lower * F t) := by gcongr
        _ = _ := by ring
    have b3 : 0 ≤ 2 * D * v t ^ 2 := by positivity
    have e2 : M * F t = (H * P) * (1 / lower) * F t + (H * P) * (1 / Real.sqrt lower) * F t := by
      simp only [hM, rate]; ring
    rw [e1, e2]; linarith
  have hanti : AntitoneOn (fun t => F t * Real.exp (-(M * t))) (Set.Ici 0) := by
    have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => F t * Real.exp (-(M * t)))
        ((F' t - M * F t) * Real.exp (-(M * t))) (Set.Ici 0) t := fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(M * t))) (Real.exp (-(M * t)) * (-(M * 1))) t :=
        (((hasDerivAt_id t).const_mul M).neg).exp
      refine ((hder t ht).mul h1.hasDerivWithinAt).congr_deriv ?_
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t ht => (hd t ht).continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht ⊢
      exact ((hd t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [((hd t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hbound t (le_of_lt ht))) (Real.exp_pos _).le
  have h0 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
  have h1 : F t ≤ F 0 * Real.exp (M * t) := by
    have := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (M * t)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have hup : 0 < upper := hlo.trans_le ((hgb 0 le_rfl).1.trans (hgb 0 le_rfl).2)
  have h2 : F 0 ≤ (upper + 1) * ((1 + l) ^ 2 * u 0 ^ 2 + v 0 ^ 2) := by
    have a1 : l ^ 2 * g 0 * u 0 ^ 2 ≤ (1 + l) ^ 2 * upper * u 0 ^ 2 := by
      have := (hgb 0 le_rfl).2
      have := hlo.trans_le (hgb 0 le_rfl).1
      gcongr; linarith
    simp only [hF]
    nlinarith [sq_nonneg (v 0), mul_nonneg hup.le (sq_nonneg (v 0)), mul_nonneg (sq_nonneg (1 + l)) (sq_nonneg (u 0))]
  have h3 : (1 + l) ^ 2 * u t ^ 2 + v t ^ 2 ≤ (4 / lower + 1) * F t := by
    have a1 : (1 + l) ^ 2 ≤ 4 * l ^ 2 := by nlinarith
    have a2 : l ^ 2 * u t ^ 2 ≤ 1 / lower * (l ^ 2 * g t * u t ^ 2) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hlo]
      nlinarith [(hgb t ht).1, mul_nonneg (sq_nonneg l) (sq_nonneg (u t))]
    have a3 : 0 ≤ l ^ 2 * g t * u t ^ 2 := by
      have := hlo.trans_le (hgb t ht).1; positivity
    have a4 : 0 ≤ 4 / lower * v t ^ 2 := by positivity
    have a5 : (1 + l) ^ 2 * u t ^ 2 ≤ 4 * (l ^ 2 * u t ^ 2) := by
      calc _ ≤ (4 * l ^ 2) * u t ^ 2 := by gcongr
        _ = _ := by ring
    have a6 : 4 * (1 / lower * (l ^ 2 * g t * u t ^ 2)) = 4 / lower * (l ^ 2 * g t * u t ^ 2) := by ring
    simp only [hF]
    have : (4 / lower + 1) * (v t ^ 2 + l ^ 2 * g t * u t ^ 2) = 4 / lower * v t ^ 2 +
      4 / lower * (l ^ 2 * g t * u t ^ 2) + v t ^ 2 + l ^ 2 * g t * u t ^ 2 := by ring
    rw [this]; linarith
  calc _ ≤ (4 / lower + 1) * F t := h3
    _ ≤ (4 / lower + 1) * (F 0 * Real.exp (M * t)) := by gcongr
    _ ≤ (4 / lower + 1) * (((upper + 1) * ((1 + l) ^ 2 * u 0 ^ 2 + v 0 ^ 2)) * Real.exp (M * t)) := by gcongr
    _ = _ := by rw [show M * t = rate lower H * t * P by rw [hM]; ring]; ring

end CritWave

open CritWave OMA.S_arxiv_1909_10020_c2 Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_10020_c2.main := by
  intro freq hf0 hf lower upper α H δ σ r hlo hup hα hα1 hH hδ hr c hc u v hs h0
  have hE : ∀ i t, 0 ≤ modeEnergy freq u v i t := fun i t => by unfold modeEnergy; positivity
  have hK : 0 < rate lower H := by
    have := Real.sqrt_pos.2 hlo
    unfold rate; positivity
  have key : ∀ t, 0 ≤ t → HasCriticalRadius freq α u v t (r - rate lower H * t / 2) := by
    intro t ht
    refine Summable.of_norm_bounded_eventually_nat (h0.mul_left ((4 / lower + 1) * (upper + 1))) ?_
    filter_upwards [hf.eventually_ge_atTop 1] with i hi
    have hD : 0 ≤ 2 * δ * freq i ^ (2 * σ) := by
      have := Real.rpow_nonneg (hf0 i) (2 * σ); positivity
    have h1 := mode hlo hα hH hi hD hc (fun t ht => (hs i t ht).1) (fun t ht => (hs i t ht).2) t ht
    rw [Real.norm_of_nonneg (mul_nonneg (hE i t) (Real.exp_pos _).le)]
    calc modeEnergy freq u v i t * Real.exp (2 * (r - rate lower H * t / 2) * freq i ^ (1 - α))
        ≤ ((4 / lower + 1) * (upper + 1) * modeEnergy freq u v i 0 *
            Real.exp (rate lower H * t * freq i ^ (1 - α))) *
            Real.exp (2 * (r - rate lower H * t / 2) * freq i ^ (1 - α)) := by
          gcongr; exact h1
      _ = (4 / lower + 1) * (upper + 1) * (modeEnergy freq u v i 0 *
            (Real.exp (rate lower H * t * freq i ^ (1 - α)) *
            Real.exp (2 * (r - rate lower H * t / 2) * freq i ^ (1 - α)))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 3; ring
  refine ⟨key, fun t ht htr => ?_⟩
  refine Summable.of_nonneg_of_le (fun i => hE i t) (fun i => ?_) (key t ht)
  refine le_mul_of_one_le_right (hE i t) (Real.one_le_exp ?_)
  have h1 : t * rate lower H ≤ 2 * r := (le_div_iff₀ hK).1 htr
  have := Real.rpow_nonneg (hf0 i) (1 - α)
  have h2 : 0 ≤ r - rate lower H * t / 2 := by linarith
  positivity
