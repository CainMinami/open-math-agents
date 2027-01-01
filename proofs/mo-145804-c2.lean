import OMAStatements.S_mo_145804_c2

open Filter Finset Topology Asymptotics MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_145804_c2.main := by
  intro hd r hr h
  apply hd
  let c := fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℝ)
  let a := max r 0
  let p : ℝ := -(1 / 2)
  have ha : 0 ≤ a := le_max_right _ _
  have hp : a < 1 / 2 := max_lt hr (by norm_num)
  have hO : (fun N : ℕ ↦ ∑ n ∈ Icc 0 N, c n) =O[atTop] (fun N ↦ (N : ℝ) ^ a) := by
    refine h.trans (IsBigO.of_bound' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (le_max_left _ _)
  have he (n : ℕ) : (ArithmeticFunction.moebius n : ℝ) / Real.sqrt n = (n : ℝ) ^ p * c n := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm, ← Real.rpow_neg (Nat.cast_nonneg _)]
  simp_rw [he]
  refine ⟨_, tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (f := fun x : ℝ ↦ x ^ p)
    (l := 0) (g := fun t ↦ t ^ (p - 1 + a)) c (by simp [c]) ?_ ?_ ?_ ?_ ?_⟩
  · intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le ht).ne')).differentiableAt
  · simp_rw [funext (fun x ↦ Real.deriv_rpow_const x p)]
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ici
    intro x hx
    exact (continuousAt_const.mul (continuousAt_id.rpow_const
      (Or.inl (zero_lt_one.trans_le hx).ne'))).continuousWithinAt
  · have hl : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 - a))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
    exact (IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow p a _
      (isBigO_refl _ _) hO (by dsimp [p]; linarith)).trans_tendsto hl
  · refine .mul_atTop_rpow_of_isBigO_rpow (p - 1) a _ ?_ ?_ le_rfl
    · simp_rw [funext (fun x ↦ Real.deriv_rpow_const x p)]
      exact (isBigO_refl _ _).const_mul_left p
    · exact (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
        isEquivalent_nat_floor.isBigO.rpow ha (eventually_ge_atTop 0)
  · apply integrableAtFilter_rpow_atTop_iff.mpr
    dsimp [p]
    linarith
