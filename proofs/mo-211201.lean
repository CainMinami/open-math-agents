import OMAStatements.S_mo_211201
import Mathlib
section
open MeasureTheory intervalIntegral Real Filter Topology UnitAddTorus BoundedContinuousFunction

theorem J_decay : Tendsto (fun a : ℝ => ∫ θ in (0:ℝ)..(2 * π), Complex.exp (a * Complex.I * cos θ))
    atTop (𝓝 0) := by
  have half : Tendsto (fun a : ℝ => ∫ θ in (0:ℝ)..π, Complex.exp (a * Complex.I * cos θ))
      atTop (𝓝 0) := by
    refine ((Real.tendsto_integral_exp_smul_cocompact
      ((Set.Ioc (-1:ℝ) 1).indicator fun t => (((√(1 - t ^ 2))⁻¹ : ℝ) : ℂ))).comp
      ((tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const two_pi_pos)).mono_right
        atBot_le_cocompact)).congr fun a => ?_
    have h := integral_deriv_smul_comp_of_deriv_nonpos (a := -1) (b := 1)
      (f := arccos) (f' := fun x => -(1 / √(1 - x ^ 2)))
      (g := fun u => Complex.exp (a * Complex.I * cos u)) continuous_arccos.continuousOn
      (fun x hx => by norm_num at hx; exact hasDerivAt_arccos hx.1.ne' hx.2.ne)
      (fun x _ => neg_nonpos.2 (by positivity))
    rw [arccos_neg_one, arccos_one, integral_symm 0] at h
    simp only [Function.comp_apply, id]
    rw [← neg_inj, ← h, integral_of_le (by norm_num),
      ← MeasureTheory.integral_indicator measurableSet_Ioc, ← MeasureTheory.integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Ioc (-1:ℝ) 1 <;> simp [hx]
    simp [← Complex.ofReal_cos, cos_arccos hx.1.le hx.2, Circle.smul_def, fourierChar_apply]
    ring_nf
    field_simp
  rw [← mul_zero (2:ℂ)]
  refine (half.const_mul 2).congr fun a => ?_
  have hc : ∀ u v : ℝ, IntervalIntegrable (fun θ : ℝ => Complex.exp (a * Complex.I * cos θ))
    volume u v := fun u v => (by fun_prop : Continuous _).intervalIntegrable u v
  have h := integral_comp_sub_left (a := 0) (b := π)
    (fun θ => Complex.exp (a * Complex.I * cos θ)) (2 * π)
  simp only [cos_two_pi_sub, sub_zero, show 2 * π - π = π by ring] at h
  rw [two_mul]
  nth_rw 2 [h]
  exact integral_add_adjacent_intervals (hc _ _) (hc _ _)

theorem char_lim (x y : ℝ) (n : Fin 2 → ℤ) (hn : n ≠ 0) : Tendsto (fun R : ℝ =>
    ∫ θ in (0:ℝ)..(2 * π), mFourier n ![((x + R * cos θ : ℝ) : UnitAddCircle),
      ((y + R * sin θ : ℝ) : UnitAddCircle)]) atTop (𝓝 0) := by
  set z : ℂ := ⟨n 0, n 1⟩
  have hz : 0 < ‖z‖ := norm_pos_iff.2 fun h => hn <| funext fun i => by
    fin_cases i
    · simpa [z] using congrArg Complex.re h
    · simpa [z] using congrArg Complex.im h
  have hc : (n 0 : ℂ) = ‖z‖ * cos z.arg := by exact_mod_cast (Complex.norm_mul_cos_arg z).symm
  have hs : (n 1 : ℂ) = ‖z‖ * sin z.arg := by exact_mod_cast (Complex.norm_mul_sin_arg z).symm
  have step : ∀ R θ : ℝ, mFourier n ![((x + R * cos θ : ℝ) : UnitAddCircle),
      ((y + R * sin θ : ℝ) : UnitAddCircle)] =
      Complex.exp (2 * π * Complex.I * (n 0 * x + n 1 * y)) *
        Complex.exp (((2 * π * ‖z‖ * R : ℝ) : ℂ) * Complex.I * cos (θ - z.arg)) := by
    intro R θ
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, fourier_coe_apply, ← Complex.exp_add]
    congr 1
    rw [hc, hs]
    push_cast [cos_sub]
    ring
  have shift : ∀ a : ℝ, ∫ θ in (0:ℝ)..(2 * π), Complex.exp (a * Complex.I * cos (θ - z.arg)) =
      ∫ θ in (0:ℝ)..(2 * π), Complex.exp (a * Complex.I * cos θ) := fun a => by
    have hp : Function.Periodic (fun u => Complex.exp (a * Complex.I * cos u)) (2 * π) :=
      cos_periodic.comp fun c : ℝ => Complex.exp (a * Complex.I * c)
    rw [integral_comp_sub_right (fun u => Complex.exp (a * Complex.I * cos u)), zero_sub,
      sub_eq_neg_add, hp.intervalIntegral_add_eq _ 0, zero_add]
  simp_rw [step, intervalIntegral.integral_const_mul, shift]
  simpa using (J_decay.comp (tendsto_id.const_mul_atTop
    (show 0 < 2 * π * ‖z‖ by positivity))).const_mul
    (Complex.exp (2 * π * Complex.I * (n 0 * x + n 1 * y)))

theorem lim_all {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure (UnitAddTorus (Fin 2))}
    {ν : ProbabilityMeasure (UnitAddTorus (Fin 2))}
    (h : ∀ n : Fin 2 → ℤ, Tendsto (fun i => ∫ x, mFourier n x ∂μ i) l (𝓝 (∫ x, mFourier n x ∂ν))) :
    Tendsto μ l (𝓝 ν) := by
  refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℂ .of_compactSpace
    (A := (mFourierSubalgebra (Fin 2)).comap (toContinuousMapStarₐ ℂ)) ?_ fun g hg => ?_
  · intro a b hab
    obtain ⟨_, ⟨f, hf, rfl⟩, hfab⟩ := mFourierSubalgebra_separatesPoints hab
    exact ⟨_, ⟨f, ⟨mkOfCompact f, hf, rfl⟩, rfl⟩, hfab⟩
  · have hi : ∀ (m : ProbabilityMeasure (UnitAddTorus (Fin 2))) (f : C(UnitAddTorus (Fin 2), ℂ)),
      Integrable f m := fun m f => (mkOfCompact f).integrable _
    change g.toContinuousMap ∈ (mFourierSubalgebra (Fin 2)).toSubalgebra.toSubmodule at hg
    rw [mFourierSubalgebra_coe] at hg
    change Tendsto (fun i => ∫ x, g.toContinuousMap x ∂μ i) l (𝓝 (∫ x, g.toContinuousMap x ∂ν))
    generalize g.toContinuousMap = F at hg ⊢
    induction hg using Submodule.span_induction with
    | mem _ hf => obtain ⟨n, rfl⟩ := hf; exact h n
    | zero => simpa using tendsto_const_nhds
    | add a b _ _ ha hb => simpa [MeasureTheory.integral_add (hi _ a) (hi _ b)] using ha.add hb
    | smul c a _ ha => simpa [MeasureTheory.integral_const_mul] using ha.const_mul c

theorem OMA.solution : type_of% @OMA.S_mo_211201.main := by
  intro x₀ f
  let m : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have : IsProbabilityMeasure m := ⟨by simp [m]⟩
  let P : C(ℝ × ℝ, UnitAddTorus (Fin 2)) := ⟨fun p => ![p.1, p.2], by fun_prop⟩
  let c (R t : ℝ) := P (x₀.1 + R * cos (2 * π * t), x₀.2 + R * sin (2 * π * t))
  have hc : ∀ R, Continuous (c R) := fun R => by fun_prop
  have hA : ∀ R, IsProbabilityMeasure (m.map (c R)) := fun R =>
    Measure.isProbabilityMeasure_map (hc R).aemeasurable
  have hB : IsProbabilityMeasure ((m.prod m).map P) :=
    Measure.isProbabilityMeasure_map P.continuous.aemeasurable
  let g := mkOfCompact (⟨fun t => f (t 0, t 1), by fun_prop⟩ : C(UnitAddTorus (Fin 2), ℝ))
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (lim_all (l := atTop)
    (μ := fun R => ⟨_, hA R⟩) (ν := ⟨_, hB⟩) fun n => ?_) g
  · convert this using 2 with R
    · refine Eq.trans ?_ (integral_map (hc R).aemeasurable (by fun_prop)).symm
      rw [← integral_of_le zero_le_one]
      exact ((integral_comp_mul_left (fun θ => f (OMA.S_mo_211201.projT2 (x₀.1 + R * cos θ,
        x₀.2 + R * sin θ))) two_pi_pos.ne').trans (by simp [OMA.S_mo_211201.circleAvg])).symm
    · refine Eq.trans ?_ (integral_map P.continuous.aemeasurable (by fun_prop)).symm
      refine Eq.trans ?_ (integral_prod (fun x => g (P x)) ((g.compContinuous P).integrable _)).symm
      simp only [OMA.S_mo_211201.torusAvg, integral_of_le zero_le_one]
      rfl
  · simp only [ProbabilityMeasure.coe_mk]
    by_cases hn : n = 0
    · simp [hn, mFourier_zero]
    have h0 : ∀ k : ℤ, k ≠ 0 → ∫ x, fourier k (x : UnitAddCircle) ∂m = 0 := fun k hk => by
      have := UnitAddCircle.integral_preimage 0 (fourier k)
      rw [zero_add] at this
      exact this.trans (integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hk one_pos))
    have h1 : ∫ t, mFourier n t ∂(m.prod m).map P = 0 := by
      rw [integral_map P.continuous.aemeasurable (by fun_prop)]
      simp only [mFourier, P, ContinuousMap.coe_mk, Fin.prod_univ_two]
      refine (integral_prod_mul (fun x : ℝ => fourier (n 0) (x : UnitAddCircle))
        (fun x : ℝ => fourier (n 1) (x : UnitAddCircle))).trans ?_
      rcases Fin.exists_fin_two.1 (Function.ne_iff.1 hn) with hi | hi <;>
        simp only [h0 _ hi, zero_mul, mul_zero]
    rw [h1, ← smul_zero (2 * π)⁻¹]
    refine ((char_lim x₀.1 x₀.2 n hn).const_smul (2 * π)⁻¹).congr fun R => ?_
    rw [integral_map (hc R).aemeasurable (by fun_prop), ← integral_of_le zero_le_one]
    exact ((integral_comp_mul_left (fun θ => mFourier n (P (x₀.1 + R * cos θ, x₀.2 + R * sin θ)))
      two_pi_pos.ne').trans (by rw [mul_zero, mul_one]; rfl)).symm
end
