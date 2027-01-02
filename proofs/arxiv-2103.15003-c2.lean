import OMAStatements.S_arxiv_2103_15003_c2

open OMA.S_arxiv_2103_15003_c2
open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15003_c2.main := by
  intro n P g hP hg
  have hnorm (t : ℝ) (x ξ : Fin n → ℝ) :
      ‖g ξ * Complex.exp (((x ⬝ᵥ ξ + t * P ξ : ℝ) : ℂ) * Complex.I)‖ = ‖g ξ‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  constructor
  · intro t x
    unfold sol
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ (hnorm t x)))
  · intro x
    unfold sol
    have hmeas (t : ℝ) :
        AEStronglyMeasurable (fun ξ =>
          g ξ * Complex.exp (((x ⬝ᵥ ξ + t * P ξ : ℝ) : ℂ) * Complex.I)) volume := by
      apply hg.aestronglyMeasurable.mul
      have hd : Measurable (fun ξ : Fin n → ℝ => x ⬝ᵥ ξ) := by
        unfold dotProduct
        fun_prop
      have hp := hd.add (measurable_const.mul hP : Measurable (fun ξ => t * P ξ))
      exact (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp hp).mul measurable_const)).aestronglyMeasurable
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun ξ => ‖g ξ‖)
    · exact Eventually.of_forall hmeas
    · exact Eventually.of_forall (fun t => ae_of_all _ (fun ξ => (hnorm t x ξ).le))
    · exact hg.norm
    · apply ae_of_all
      intro ξ
      have hc : Continuous (fun t : ℝ =>
          g ξ * Complex.exp (((x ⬝ᵥ ξ + t * P ξ : ℝ) : ℂ) * Complex.I)) := by
        fun_prop
      exact hc.continuousAt
