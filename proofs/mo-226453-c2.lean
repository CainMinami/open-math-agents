import OMAStatements.S_mo_226453_c2

open MeasureTheory AddCircle OMA.S_mo_226453_c2

private noncomputable def coeff (μ : ComplexMeasure I) (n : ℤ) : ℂ :=
  integrate μ (fun x => (x.val : ℂ) ^ n.natAbs)

private lemma read_coeff (μ : ComplexMeasure I) (g : Boundary) (hg : Represents μ g)
    (n : ℤ) : fourierCoeff g n = coeff μ n := by
  simpa [coeff, fourierCoeff, smul_eq_mul] using (hg {n} (fun _ => 1)).symm

private lemma represent (μ : ComplexMeasure I) (g : Boundary)
    (hg : ∀ n, fourierCoeff g n = coeff μ n) : Represents μ g := by
  intro s a
  have hw := μ.integrable_rnDeriv (control μ)
  have hi (n : ℤ) : Integrable (fun x : I =>
      (x.val : ℂ) ^ n.natAbs * μ.rnDeriv (control μ) x) (control μ) := by
    apply hw.bdd_mul (c := 1)
    · exact (by fun_prop : Continuous (fun x : I => (x.val : ℂ) ^ n.natAbs)).aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr x.property)
  have hj (n : ℤ) : Integrable (fun t => fourier (-n) t * g t) haarAddCircle :=
    ((Lp.memLp g).integrable (by norm_num)).fourier_smul (-n)
  unfold integrate
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum s (fun n _ => (hi n).const_mul (a n)),
      integral_finsetSum s (fun n _ => (hj n).const_mul (a n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, integral_const_mul]
  exact congrArg (a n * ·) (hg n).symm

theorem OMA.solution : type_of% @OMA.S_mo_226453_c2.main := by
  intro μ
  constructor
  · intro h
    have hs : Summable (fun n : ℤ => ‖coeff μ n‖ ^ 2) := by
      rw [summable_int_iff_summable_nat_and_neg]
      constructor <;> simpa [coeff] using h
    have hm : Memℓp (coeff μ) 2 := by
      apply memℓp_gen
      simpa using hs
    let v : lp (fun _ : ℤ => ℂ) 2 := ⟨coeff μ, hm⟩
    let g : Boundary := fourierBasis.repr.symm v
    have he : fourierBasis.repr g = v := fourierBasis.repr.apply_symm_apply v
    refine ⟨g, represent μ g ?_, ?_⟩
    · intro n
      rw [← fourierBasis_repr, he]
    · intro f hf
      apply (fourierBasis (T := 1)).repr.injective
      rw [he]
      apply lp.ext
      funext n
      rw [fourierBasis_repr]
      exact read_coeff μ f hf n
  · rintro ⟨g, hg, _⟩
    have hs := (hasSum_sq_fourierCoeff g).summable
    simp_rw [read_coeff μ g hg] at hs
    simpa [coeff] using (summable_int_iff_summable_nat_and_neg.mp hs).1
