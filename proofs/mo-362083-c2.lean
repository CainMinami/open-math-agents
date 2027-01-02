import OMAStatements.S_mo_362083_c2
open MeasureTheory ProbabilityTheory OMA.S_mo_362083_c2
open scoped ENNReal

namespace JumpProof
variable {n : ℕ} (h q : Kernel (State n) (State n))
  (g : State n × State n → ℝ)

lemma mw : Measurable weight :=
  measurable_id.exp.ennreal_ofReal
lemma mr : Measurable (rate h) :=
  (h.measurable_coe MeasurableSet.univ).ennreal_toReal

lemma ml (gc : Continuous g) (t : ℝ) : Measurable (likelihood h q g t) := by
  have M (k : ℕ) : Measurable (fun p : State n × ℝ × Steps n =>
      logRatio h q g k p.1 p.2.1 p.2.2) := by
    induction k with
    | zero =>
      simp only [logRatio]
      exact measurable_snd.fst.mul (((mr q).comp measurable_fst).sub
        ((mr h).comp measurable_fst))
    | succ k ih =>
      simp only [logRatio]
      apply Measurable.add
      · have mq := mr q
        have mh := mr h
        have mg := gc.measurable
        fun_prop
      · exact ih.comp (show Measurable (fun p : State n × ℝ × Steps n =>
          ((p.2.2 0).2, p.2.1 - (p.2.2 0).1, fun i : ℕ => p.2.2 (i+1))) by
            fun_prop)
  apply measurable_from_prod_countable_right
  intro k
  exact mw.comp ((M k).comp (show Measurable (fun p : State n × Steps n =>
      (p.1,t,p.2)) by fun_prop))

lemma mult (a b : ℝ) : weight a * weight b = weight (a+b) := by
  unfold weight
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma changeSector (gc : Continuous g)
    (tilt : ∀ x, q x = (h x).withDensity (fun y => weight (-g (x,y))))
    (k : ℕ) (x : State n) (t a : ℝ) (F : Steps n → ℝ≥0∞) :
    sector q k x t (fun w => weight (a + logRatio h q g k x t w) * F w) =
      weight a * sector h k x t F := by
  induction k generalizing x t a F with
  | zero =>
    simp only [sector, logRatio, ← mul_assoc, mult]
    congr 2
    ring
  | succ k ih =>
    rw [sector, sector, ← lintegral_const_mul' (weight a) _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro s
    have mg : Measurable (fun y => weight (-g (x,y))) :=
      mw.comp (gc.measurable.comp (measurable_const.prodMk measurable_id)).neg
    rw [tilt x, lintegral_withDensity_eq_lintegral_mul_non_measurable _ mg
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _,
      ← lintegral_const_mul' (weight a) _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro y
    simp only [Pi.mul_apply, logRatio, prepend, ← add_assoc]
    rw [ih y (t-s) (a + s * (rate q x - rate h x) + g (x,y)) (fun w => F (prepend s y w))]
    simp only [← mul_assoc, mult]
    congr 2
    ring

end JumpProof

open JumpProof

theorem OMA.solution : type_of% @OMA.S_mo_362083_c2.main := by
  intro n h q hf qf off g gc gb tilt ρ hρ t ht μ ν hμ hν law₁ law₂
  have mL := ml h q g gc t
  have eq : μ = ν.withDensity (likelihood h q g t) := by
    ext A hA
    rw [withDensity_apply _ hA, ← lintegral_indicator hA,
      ← lintegral_indicator_one hA, law₁ (A.indicator 1) (measurable_one.indicator hA),
      law₂ _ (mL.indicator hA)]
    apply tsum_congr
    intro k
    apply lintegral_congr
    intro x
    have H := changeSector h q g gc tilt k x t 0
      (fun w => A.indicator 1 (k,x,w))
    have one : weight 0 = 1 := by simp [weight]
    simp only [zero_add, one, one_mul] at H
    rw [← H]
    congr 1
    funext w
    by_cases hw : (k,x,w) ∈ A <;> simp [hw, likelihood]
  exact ⟨eq, by rw [eq]; exact Measure.rnDeriv_withDensity ν mL⟩
