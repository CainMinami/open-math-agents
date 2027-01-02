import OMAReductions.R_LennonPittel_lennon_pittel_conjecture_R1_H2_R1

open MeasureTheory
open scoped ENNReal

-- For fixed `n` there are finitely many profiles, so the integrand is bounded by the finite sum of
-- all its values, and the uniform law is a probability measure.
theorem OMA.solution : OMA.R_LennonPittel_lennon_pittel_conjecture_R1_H2_R1.H1 := by
  intro n
  set g : StableMarriage.Profile n → ℝ≥0∞ := fun p => ENNReal.ofReal
    (StableMarriage.expectedNumStableMatchings n / (StableMarriage.numStableMatchings p : ℝ))
  calc ∫⁻ p, g p ∂(StableMarriage.uniformProfile n).toMeasure
      ≤ ∫⁻ _, (∑ q, g q) ∂(StableMarriage.uniformProfile n).toMeasure :=
        lintegral_mono fun p => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p)
    _ = (∑ q, g q) * (StableMarriage.uniformProfile n).toMeasure Set.univ := lintegral_const _
    _ < ∞ := ENNReal.mul_lt_top
        (ENNReal.sum_lt_top.mpr fun q _ => ENNReal.ofReal_lt_top) (measure_lt_top _ _)
