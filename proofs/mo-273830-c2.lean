import OMAStatements.S_mo_273830_c2

open OMA.S_mo_273830_c2 MeasureTheory ProbabilityTheory Matrix Complex
open scoped RealInnerProductSpace
noncomputable section
namespace GaussianExpansion
variable {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (c : V n)
  (μ : Measure (V n)) [IsFiniteMeasure μ]

def phase (t : V n) : ℂ := exp (↑⟪t, c⟫ * I)
def q (t : V n) : ℂ := ↑(t ⬝ᵥ S *ᵥ t)

lemma swap (hS : S.PosDef) :
    (∫ x, charFun μ x ∂multivariateGaussian c S) =
      ∫ t, phase c t * exp (-q S t / 2) ∂μ := by
  simp only [charFun_apply]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp_rw [real_inner_comm _ t]
    rw [← charFun_apply, charFun_multivariateGaussian hS.posSemidef]
    simp only [phase, q, sub_eq_add_neg, exp_add, neg_div]
  · refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
    · unfold Function.uncurry
      fun_prop
    · simp [Function.uncurry]

def mon {k : ℕ} (p : Fin k → Fin n × Fin n) (t : V n) : ℂ :=
  (∏ i, (t (p i).1 : ℂ)) * (∏ i, (t (p i).2 : ℂ)) * phase c t

lemma intMon (hm : ∀ k : ℕ, MemLp id k μ) {k : ℕ} (p : Fin k → Fin n × Fin n) :
    Integrable (mon c p) μ := by
  refine (hm (k+k)).integrable_norm_pow'.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · unfold mon phase
    fun_prop
  · simp only [mon, phase, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_prod,
      norm_real, Real.norm_eq_abs, id_eq, pow_add]
    have h (a : Fin k → Fin n) : (∏ i, |t (a i)|) ≤ ‖t‖ ^ k := by
      simpa using (Finset.prod_le_prod (s := Finset.univ)
        (fun i _ => abs_nonneg (t (a i))) (fun i _ => PiLp.norm_apply_le t (a i)))
    exact mul_le_mul (h _) (h _) (by positivity) (by positivity)

lemma quad (t : V n) (k : ℕ) :
    (∑ p : Fin k → Fin n × Fin n, (∏ i, (S (p i).1 (p i).2 : ℂ)) * mon c p t)
      = q S t ^ k * phase c t := by
  have h : q S t = ∑ a : Fin n × Fin n, (S a.1 a.2 : ℂ) * t a.1 * t a.2 := by
    simp only [q, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum,
      ofReal_sum, ofReal_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, Fintype.sum_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [mon, Finset.prod_mul_distrib]
  ring

lemma term (hm : ∀ k : ℕ, MemLp id k μ) (k : ℕ) :
    heatTerm S (charFun μ) c k =
      ∫ t, phase c t * ((-q S t / 2) ^ k / (k.factorial : ℂ)) ∂μ := by
  let w := fun p : Fin k → Fin n × Fin n => ∏ i, (S (p i).1 (p i).2 : ℂ)
  have h : heatTerm S (charFun μ) c k =
      (∫ t, ∑ p, w p * (I ^ (k+k) * mon c p t) ∂μ) / (2 ^ k * (k.factorial : ℂ)) := by
    rw [integral_finsetSum _ (fun p _ => ((intMon c μ hm p).const_mul _).const_mul _)]
    simp only [heatTerm, iteratedFDeriv_charFun (hm (k+k)), Fin.prod_univ_add,
      Fin.append_left, Fin.append_right, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, ofReal_mul, ofReal_prod, integral_const_mul, w, mon, phase]
  rw [h, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [w, mul_left_comm _ (I ^ (k+k)), ← Finset.mul_sum, quad]
  rw [show I ^ (k+k) = (-1 : ℂ) ^ k by rw [← two_mul, pow_mul, I_sq]]
  rw [div_pow, neg_eq_neg_one_mul (q S t), mul_pow]
  ring
end GaussianExpansion

open GaussianExpansion

theorem OMA.solution : type_of% @OMA.S_mo_273830_c2.main := by
  intro n S hS c μ _ hm hg
  rw [swap S c μ hS]
  let F := fun (k : ℕ) (t : V n) => phase c t * ((-q S t / 2) ^ k / (k.factorial : ℂ))
  let b := fun (k : ℕ) (t : V n) => ‖-q S t / 2‖ ^ k / (k.factorial : ℝ)
  have hb (t : V n) : HasSum (fun k => b k t) (Real.exp (|t ⬝ᵥ S *ᵥ t| / 2)) := by
    simpa [b, q, Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (|t ⬝ᵥ S *ᵥ t| / 2)
  refine HasSum.congr_fun (hasSum_integral_of_dominated_convergence (μ := μ) (F := F)
    b ?_ ?_ ?_ ?_ ?_) (term S c μ hm)
  · intro k
    unfold F phase q
    simp only [dotProduct, mulVec]
    fun_prop
  · intro k
    refine Filter.Eventually.of_forall fun t => ?_
    simp [F, phase, b, norm_pow]
  · exact Filter.Eventually.of_forall fun t => (hb t).summable
  · simp_rw [fun t => (hb t).tsum_eq]
    exact hg
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-q S t / 2)).mul_left (phase c t)

