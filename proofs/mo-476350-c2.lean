import OMAStatements.S_mo_476350_c2
import Mathlib

namespace W476350

open MeasureTheory OMA.S_mo_476350_c2

lemma sol_eq_min : sol = fun x => min x (x / 2) := by
  funext x
  unfold sol
  split_ifs with h
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]

lemma sol_left {x : ℝ} (hx : x < 0) : HasDerivAt sol 1 x := by
  have h : sol =ᶠ[nhds x] fun y => y := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [sol, le_of_lt (show y < 0 from hy)]
  exact (hasDerivAt_id' x).congr_of_eventuallyEq h

lemma sol_right {x : ℝ} (hx : 0 < x) : HasDerivAt sol (1 / 2) x := by
  have h : sol =ᶠ[nhds x] fun y => y / 2 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [sol, not_le.mpr (show 0 < y from hy)]
  have := (hasDerivAt_id' x).div_const 2
  exact this.congr_of_eventuallyEq h

lemma not_diff : ¬ DifferentiableAt ℝ sol 0 := by
  intro hd
  have h := hd.hasDerivAt
  have h1 : HasDerivWithinAt sol 1 (Set.Iio 0) 0 := by
    have := (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt (s := Set.Iio 0)
    refine this.congr (fun y hy => ?_) ?_
    · simp [sol, le_of_lt (show y < 0 from hy)]
    · simp [sol]
  have h2 : HasDerivWithinAt sol (1 / 2) (Set.Ioi 0) 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).div_const 2).hasDerivWithinAt (s := Set.Ioi 0)
    refine this.congr (fun y hy => ?_) ?_
    · simp [sol, not_le.mpr (show 0 < y from hy)]
    · simp [sol]
  have e1 := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ (h.hasDerivWithinAt) h1
  have e2 := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ (h.hasDerivWithinAt) h2
  rw [e1] at e2
  norm_num at e2

lemma deriv_sol (x : ℝ) : deriv sol x = if x < 0 then 1 else if 0 < x then 1 / 2 else 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [if_pos hx]; exact (sol_left hx).deriv
  · subst hx; simp only [lt_irrefl, if_false]
    exact deriv_zero_of_not_differentiableAt not_diff
  · rw [if_neg (not_lt.mpr hx.le), if_pos hx]; exact (sol_right hx).deriv

lemma flux (x : ℝ) (hx : x ≠ 0) : coef x * deriv sol x = 1 := by
  rw [deriv_sol]
  rcases lt_or_gt_of_ne hx with h | h
  · simp [coef, h, le_of_lt h]
  · simp [coef, not_le.mpr h, not_lt.mpr h.le, h]

lemma no_rep : ¬ ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), deriv sol x = g x := by
  rintro ⟨g, hg, hae⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg (1 / 8) (by norm_num)
  set ε := min δ 1 with hε
  have hε0 : 0 < ε := lt_min hδ one_pos
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hL : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-ε) 0)), deriv sol x = g x :=
    ae_restrict_of_ae_restrict_of_subset
      (fun y (hy : y ∈ Set.Ioo (-ε) 0) => (⟨by linarith [hy.1], by linarith [hy.2]⟩ :
        y ∈ Set.Ioo (-1 : ℝ) 1)) hae
  have hR : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 ε)), deriv sol x = g x :=
    ae_restrict_of_ae_restrict_of_subset
      (fun y (hy : y ∈ Set.Ioo 0 ε) => (⟨by linarith [hy.1], by linarith [hy.2]⟩ :
        y ∈ Set.Ioo (-1 : ℝ) 1)) hae
  obtain ⟨x, hx, hxg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by rw [Real.volume_Ioo]; simp [hε0]) hL
  obtain ⟨y, hy, hyg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by rw [Real.volume_Ioo]; simp [hε0]) hR
  rw [(sol_left hx.2).deriv] at hxg
  rw [(sol_right hy.1).deriv] at hyg
  have hx' : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hy' : dist y 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have a1 := hball hx'
  have a2 := hball hy'
  rw [Real.dist_eq, ← hxg] at a1
  rw [Real.dist_eq, ← hyg] at a2
  have b1 := (abs_lt.mp a1)
  have b2 := (abs_lt.mp a2)
  linarith [b1.1, b1.2, b2.1, b2.2]

lemma weak (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (h0 : φ (-1) = 0) (h1 : φ 1 = 0) :
    ∫ x in (-1 : ℝ)..1, coef x * deriv sol x * deriv φ x = 0 := by
  have hcongr : (∫ x in (-1 : ℝ)..1, coef x * deriv sol x * deriv φ x) =
      ∫ x in (-1 : ℝ)..1, deriv φ x := by
    apply intervalIntegral.integral_congr_ae
    have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [this] with x hx _
    rw [flux x hx, one_mul]
  rw [hcongr, intervalIntegral.integral_deriv_eq_sub' φ rfl
    (fun x _ => (hφ.differentiable one_ne_zero) x)
    ((hφ.continuous_deriv le_rfl).continuousOn), h0, h1, sub_zero]

end W476350

theorem OMA.solution : type_of% @OMA.S_mo_476350_c2.main := by
  refine ⟨fun x => ?_, ?_, fun x hx => ?_, W476350.weak, W476350.not_diff, W476350.no_rep⟩
  · unfold OMA.S_mo_476350_c2.coef; split_ifs <;> norm_num
  · rw [W476350.sol_eq_min]
    have h1 : LipschitzWith 1 (fun x : ℝ => x) := LipschitzWith.id
    have h2 : LipschitzWith 1 (fun x : ℝ => x / 2) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
      norm_num
    simpa using h1.min h2
  · rcases lt_or_gt_of_ne hx with h | h
    · simpa [OMA.S_mo_476350_c2.coef, le_of_lt h] using W476350.sol_left h
    · simpa [OMA.S_mo_476350_c2.coef, not_le.mpr h] using W476350.sol_right h
