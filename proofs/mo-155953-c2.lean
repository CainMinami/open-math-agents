import OMAStatements.S_mo_155953_c2

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_155953_c2
open scoped Topology

private theorem renewal :
    IsMarkovRenewal (Measure.dirac ()) (fun _ _ => (0 : Fin 1))
      (fun n _ => (n : ℝ)) := by
  refine ⟨fun _ => measurable_const, fun _ => measurable_const,
    Eventually.of_forall (fun _ => ⟨Nat.cast_zero, fun _ _ h => Nat.cast_le.mpr h⟩),
    fun _ => ⟨Measure.dirac 0, inferInstance⟩,
    fun _ => ⟨Measure.dirac 1, inferInstance⟩, ?_⟩
  intro n i H _ _ A B _ _
  by_cases ha : (0 : Fin 1) ∈ A <;> by_cases hb : (1 : ℝ) ∈ B <;>
    simp [ha, hb, Measure.dirac_apply, Set.indicator]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155953_c2.main) := by
  intro h
  have existsTime (m : ℝ) : ∃ n : ℕ, m < (n : ℝ) := exists_nat_gt m
  obtain ⟨μ, σ, _, hd⟩ := h Unit (Measure.dirac ()) 1 Nat.zero_lt_one
    _ _ renewal (fun m _ => Nat.find (existsTime m)) (fun _ => measurable_const)
    (fun m => Eventually.of_forall fun _ =>
      ⟨Nat.find_spec (existsTime m), fun _ hn => Nat.find_min' (existsTime m) hn⟩)
  have hc := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
    (hd.tendsto.comp tendsto_natCast_atTop_atTop) 1).norm
  have he : ‖charFun (gaussianReal 0 1) 1‖ = 1 := by
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id, Measure.map_dirac] at hc
    refine tendsto_nhds_unique hc ?_
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' (Eventually.of_forall fun n => ?_)
    change 1 = ‖charFun (Measure.dirac
      (((Nat.find (existsTime (n : ℝ)) : ℝ) - n * μ) / (Real.sqrt n * σ))) 1‖
    rw [charFun_dirac, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_gaussianReal, Complex.norm_exp] at he
  norm_num [Real.exp_eq_one_iff] at he
