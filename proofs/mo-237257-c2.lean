import OMAStatements.S_mo_237257_c2

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_237257_c2
open scoped Topology

noncomputable section

private def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
private instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

private def valX (b : Bool) : ℝ := if b then 0 else 2
private def signX (b : Bool) : ℝ := 2 * hit 1 (valX b) - 1

private lemma average (f : Bool → ℝ) :
    ∫ b, f b ∂coin = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [coin, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  ring

private lemma scaling (n : ℕ) (s : ℝ) :
    (n : ℝ) ^ ((1 + (1/2 : ℝ)) / 2) * (s / n - 1/2) *
      (2 * (n : ℝ) ^ (-(1/4 : ℝ))) =
    (Real.sqrt n)⁻¹ * (2 * s - n) := by
  by_cases hn : n = 0
  · subst n
    norm_num [Real.zero_rpow]
  have hp : 0 < (n : ℝ) := by positivity
  have he : (n : ℝ) ^ ((1 + (1/2 : ℝ)) / 2) * (n : ℝ) ^ (-(1/4 : ℝ)) =
      Real.sqrt n := by
    rw [← Real.rpow_add hp, Real.sqrt_eq_rpow]
    norm_num
  rw [show ∀ x y z : ℝ, x * y * (2 * z) = x * z * (2 * y) by intros; ring, he]
  have hs := Real.sq_sqrt hp.le
  have hsp := Real.sqrt_pos.2 hp
  field_simp
  rw [hs]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237257_c2.main) := by
  intro claim
  obtain ⟨Ω, m, P, B, hm, law, ind, prob⟩ := exists_iid ℕ coin
  have same (i : ℕ) : IdentDistrib (B i) (B 0) P P :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (law i).map_eq.trans (law 0).map_eq.symm⟩
  have avg (f : Bool → ℝ) :
      ∫ w, f (B 0 w) ∂P = (f true + f false) / 2 :=
    ((law 0).integral_comp (f := f) (measurable_of_finite f).aestronglyMeasurable).trans
      (average f)
  let X := fun i => valX ∘ B i
  have mx (i : ℕ) : Measurable (X i) := (measurable_of_finite valX).comp (hm i)
  have lp (i : ℕ) : MemLp (X i) 2 P := by
    refine MemLp.of_bound (mx i).aestronglyMeasurable 2 (.of_forall fun w => ?_)
    change ‖valX (B i w)‖ ≤ 2
    cases B i w <;> norm_num [valX]
  obtain ⟨Ω', m', Q, prob', Z, _, conv⟩ :=
    claim Ω P X mx lp (ind.comp (fun _ => valX) (fun _ => measurable_of_finite _))
      (fun i => (same i).comp (measurable_of_finite valX)) 1 (1/2)
      (by norm_num) (by norm_num) (by norm_num)
  have marginal : TendstoInDistribution (fun n => localProcess P X 1 (1/2) n 0)
      atTop (Z 0) (fun _ => P) Q :=
    (conv 1 (fun _ => 0)).continuous_comp (g := fun v : Fin 1 → ℝ => v 0) (continuous_apply _)
  let c := fun n : ℕ => 2 * (n : ℝ) ^ (-(1/4 : ℝ))
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa [c, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
  have cp : TendstoInMeasure P (fun n _ => c n) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ => hc)
  have sl := marginal.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) cp (fun _ => aemeasurable_const)
  let R := fun i => signX ∘ B i
  have h0 : ∫ w, R 0 w ∂P = 0 := by
    exact (avg signX).trans (by norm_num [signX, hit, valX])
  have h1 : ∫ w, (R 0 ^ 2) w ∂P = 1 := by
    refine Eq.trans (avg (fun b => signX b ^ 2)) ?_
    norm_num [signX, hit, valX]
  have clt := tendstoInDistribution_inv_sqrt_mul_sum (X := R)
    (HasLaw.id (μ := gaussianReal 0 1)) h0 h1
    (ind.comp (fun _ => signX) (fun _ => measurable_of_finite _))
    (fun i => (same i).comp (measurable_of_finite signX))
  have hf : ∫ w, hit 1 (X 0 w) ∂P = 1/2 :=
    (avg (fun b => hit 1 (valX b))).trans (by norm_num [hit, valX])
  have zero : TendstoInDistribution
      (fun (n : ℕ) w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, R i w)
      atTop (fun _ => (0 : ℝ)) (fun _ => P) Q := by
    refine sl.congr (fun n => .of_forall fun w => ?_) (.of_forall fun w => mul_zero _)
    simp only [localProcess, zero_mul, add_zero, hf]
    simp only [R, Function.comp_apply, signX, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact scaling n (∑ i ∈ Finset.range n, hit 1 (X i w))
  have eq := tendstoInDistribution_unique _ clt zero
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  simpa [Measure.map_const] using congrArg (fun μ : Measure ℝ => μ {0}) eq
