import OMAReductions.R_mo_117478_R1
import Mathlib

open OMA.S_mo_117478 MeasureTheory

theorem OMA.solution : OMA.R_mo_117478_R1.H3 := by
  intro c hc C hC r hr
  have key (s : Set Space) : admissible s = Set.Ici 0 :=
    Set.ext fun C => ⟨fun h => h.1, fun hC => ⟨hC, fun u hu hc => by
      obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).1 hc.isCompact.ne_univ
      have : u = 0 := funext fun x =>
        hu.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (Set.mem_univ z) (notMem_tsupport_iff_eventuallyEq.mp hz) (Set.mem_univ x)
      simp [this, den]⟩⟩
  rw [key] at hc hC
  obtain rfl := hc.unique isLeast_Ici
  let B : Set Space := Metric.ball (EuclideanSpace.single 0 2) 1
  let m : Space → ℝ := B.indicator 1
  have hB : B ⊆ half := fun x hx => by
    have h := (PiLp.norm_apply_le (x - EuclideanSpace.single 0 2) 0).trans_lt
      (mem_ball_iff_norm.mp hx)
    simp [abs_lt] at h
    show 0 < x 0
    linarith
  have hm : Integrable m := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  have hv : ∫ x in half, m x = volume.real B := by
    rw [integral_indicator_one measurableSet_ball, measureReal_restrict_apply measurableSet_ball,
      Set.inter_eq_left.mpr hB]
  have : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hd : 0 < den (∫ x in half, m x) (∫ x in half, m x) := by
    rw [hv]; unfold den; positivity
  refine ⟨0, m, m, integrable_zero .., hm, hm, hd, ?_, fun n => ?_⟩
  · simpa using mul_neg_of_neg_of_pos (by linarith : 2 * r < 0) hd
  · simpa [den] using mul_nonneg (α := ℝ) hC (by positivity)
