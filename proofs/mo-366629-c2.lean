import OMAStatements.S_mo_366629_c2

open MeasureTheory intervalIntegral OMA.S_mo_366629_c2
noncomputable section

private def ramp (a s : ℝ) := max (s - a) 0

private lemma ramp_iter (a : ℝ) (ha : 0 ≤ a) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    iter (ramp a) k t = (ramp a t) ^ (k+1) / (k+1).factorial := by
  induction k generalizing t with
  | zero => simp [iter]
  | succ k ih =>
    simp only [iter]
    rw [integral_congr (g := fun s => ramp a s ^ (k+1) / (k+1).factorial) (by
      rw [Set.uIcc_of_le ht]
      exact fun s hs => ih s hs.1), intervalIntegral.integral_div]
    by_cases h : t ≤ a
    · rw [integral_congr (g := fun _ => (0 : ℝ)) (by
        rw [Set.uIcc_of_le ht]
        intro s hs
        simp [ramp, max_eq_right (sub_nonpos.mpr (hs.2.trans h))]), intervalIntegral.integral_zero]
      simp [ramp, max_eq_right (sub_nonpos.mpr h)]
    have hat := le_of_not_ge h
    have hc : Continuous (fun s => ramp a s ^ (k+1)) := by unfold ramp; fun_prop
    rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a t)]
    rw [integral_congr (a := 0) (b := a) (g := fun _ => (0 : ℝ)) (by
      rw [Set.uIcc_of_le ha]
      intro s hs
      simp [ramp, max_eq_right (sub_nonpos.mpr hs.2)]), intervalIntegral.integral_zero, zero_add]
    rw [integral_congr (g := fun s => (s - a) ^ (k+1)) (by
      rw [Set.uIcc_of_le hat]
      intro s hs
      simp [ramp, max_eq_left (sub_nonneg.mpr hs.1)])]
    rw [integral_comp_sub_right (fun s : ℝ => s ^ (k+1)) a, integral_pow]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero, ramp,
      max_eq_left (sub_nonneg.mpr hat), Nat.factorial_succ (k+1), Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
    ring

private lemma half_ramp (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ s in (0 : ℝ)..1, (1 - s) ^ ((1 : ℝ)/2 - 1) * ramp (1-r^2) s) =
      4 / 3 * r ^ 3 := by
  have hr2 : r^2 ≤ 1 := by nlinarith
  let F := fun u : ℝ => u ^ ((1 : ℝ)/2 - 1) * max (r^2 - u) 0
  rw [integral_congr (g := fun s => F (1-s)) (by
    intro s _
    simp only [F, ramp, show s - (1-r^2) = r^2 - (1-s) by ring]),
    integral_comp_sub_left F 1, sub_self, sub_zero]
  have cut : (∫ u in (0 : ℝ)..1, F u) = ∫ u in (0 : ℝ)..r^2, F u := by
    rw [integral_of_le zero_le_one, integral_of_le (sq_nonneg r)]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    funext u
    by_cases hu : u ≤ r^2
    · simp [Set.indicator, hu, hu.trans hr2]
    · simp [Set.indicator, hu, F, max_eq_right (sub_nonpos.mpr (le_of_not_ge hu))]
  rw [cut, integral_congr (g := fun u => r^2 * u ^ ((1 : ℝ)/2 - 1) - u ^ ((1 : ℝ)/2)) (by
    rw [Set.uIcc_of_le (sq_nonneg r)]
    intro u hu
    simp only [F, max_eq_left (sub_nonneg.mpr hu.2)]
    by_cases hz : u = 0
    · norm_num [hz, Real.zero_rpow]
    have he := Real.rpow_add_one hz ((1 : ℝ)/2 - 1)
    rw [sub_add_cancel] at he
    rw [he]
    ring)]
  have h1 : (-1 : ℝ) < 1/2 - 1 := by norm_num
  have h2 : (-1 : ℝ) < 1/2 := by norm_num
  rw [intervalIntegral.integral_sub ((intervalIntegrable_rpow' h1).const_mul _) (intervalIntegrable_rpow' h2),
    intervalIntegral.integral_const_mul, integral_rpow (.inl h1), integral_rpow (.inl h2),
    sub_add_cancel, Real.rpow_add_one (pow_ne_zero 2 hr.ne'), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hr.le, Real.zero_rpow (by norm_num : (1 : ℝ)/2 ≠ 0),
    Real.zero_rpow (by norm_num : (1 : ℝ)/2 + 1 ≠ 0)]
  ring

open Filter

-- Subtract the partial sums at r and r/2 to remove the constant term.
private lemma even_series (b : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (H : ∀ r : ℝ, 0 < r → r ≤ 1 →
      Tendsto (fun n => ∑ k ∈ Finset.range n, b k * (r^2)^k) atTop (nhds (c*r))) : False := by
  have hb : Tendsto (fun n => ∑ k ∈ Finset.range n, b k) atTop (nhds c) := by
    simpa using H 1 zero_lt_one le_rfl
  have hz : Tendsto b atTop (nhds 0) := by
    simpa [Function.comp_def, Finset.sum_range_succ] using (hb.comp (tendsto_add_atTop_nat 1)).sub hb
  obtain ⟨B, hB⟩ := hz.abs.bddAbove_range
  have hbound (k : ℕ) : |b k| ≤ B := hB (Set.mem_range_self k)
  have hnonneg := (abs_nonneg _).trans (hbound 0)
  let r := min (1/2) (c / (16 * (B+1)))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1/2 := min_le_left _ _
  have small : r * (16 * (B+1)) ≤ c :=
    (le_div_iff₀ (by positivity : 0 < 16 * (B+1))).mp (min_le_right _ _)
  have bound : c*r - c*(r/2) ≤ (B * (2*r^2)) * (1 - 1/2)⁻¹ := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).mul_left (B * (2*r^2))
    refine le_of_tendsto_of_tendsto' ((H r hr (by linarith)).sub (H (r/2) (by linarith)
      (by linarith))) hg.tendsto_sum_nat ?_
    intro n
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_sub, mul_assoc B]
    cases k with
    | zero => simp; positivity
    | succ k =>
      have h : 0 ≤ (r^2)^(k+1) - ((r/2)^2)^(k+1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _)
      refine mul_le_mul ((le_abs_self _).trans (hbound _)) ?_ h hnonneg
      apply (sub_le_self _ (by positivity)).trans
      rw [pow_succ (r^2) k, pow_succ (1/2 : ℝ) k, show 2*r^2 * ((1/2 : ℝ)^k * (1/2)) = (1/2 : ℝ)^k * r^2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _) (sq_nonneg _)
  norm_num at bound
  nlinarith [mul_le_mul_of_nonneg_left small hr.le]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366629_c2.main) := by
  rintro ⟨f, hf⟩
  have hg := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1/2)
  refine even_series (fun k => f k (1/2) 1 / (k+1).factorial)
    (1 / Real.Gamma (1/2) * (4/3)) (by positivity) ?_
  intro r hr hr1
  have H := hf (1/2) (by norm_num) 1 zero_lt_one (ramp (1-r^2)) (by unfold ramp; fun_prop)
  rw [half_ramp r hr hr1] at H
  have S := H.const_mul (1 / r^2)
  rw [show 1 / r^2 * (1 / Real.Gamma (1/2) * (4/3 * r^3)) =
      1 / Real.Gamma (1/2) * (4/3) * r by field_simp] at S
  refine S.congr' (Eventually.of_forall fun n => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ramp_iter _ (by nlinarith) k 1 zero_le_one,
    show ramp (1-r^2) 1 = r^2 by unfold ramp; rw [sub_sub_cancel, max_eq_left (sq_nonneg r)]]
  field_simp
  ring

end
