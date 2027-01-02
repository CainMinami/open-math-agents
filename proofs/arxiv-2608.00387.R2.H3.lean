import OMAReductions.R_arxiv_2608_00387_R2

-- Credit: @Qwert-ly

/-!
# Euler's product at one half

The truncated series satisfies a dilation identity with just one error term.
Iterating at successive powers of one half introduces the finite Euler products.
The total error is bounded by the absolute value of the last coefficient.
-/

noncomputable section

open Filter
open scoped Topology

private def halfPow (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private def eulerCoeff (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j / ∏ i ∈ Finset.range j, ((2 : ℝ) ^ (i + 1) - 1)

private def eulerSum (L : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (L + 1), eulerCoeff j * x ^ j

private def eulerProd (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - halfPow (i + 1))

private theorem halfPow_nonneg (n : ℕ) : 0 ≤ halfPow n :=
  pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n

private theorem halfPow_le_one (n : ℕ) : halfPow n ≤ 1 :=
  pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

private theorem halfPow_step (n : ℕ) : halfPow n = 2 * halfPow (n + 1) := by
  unfold halfPow
  rw [pow_succ]
  ring

private theorem halfPow_limit : Tendsto halfPow atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

private theorem eulerCoeff_succ (j : ℕ) :
    eulerCoeff (j + 1) = -eulerCoeff j / (2 ^ (j + 1) - 1) := by
  unfold eulerCoeff
  rw [Finset.prod_range_succ, pow_succ (-1 : ℝ), mul_neg_one, div_mul_eq_div_div, neg_div]

private theorem eulerCoeff_bound (j : ℕ) : |eulerCoeff j| ≤ 2 * halfPow j := by
  induction j with
  | zero => norm_num [eulerCoeff, halfPow]
  | succ j ih =>
    cases j with
    | zero => norm_num [eulerCoeff, halfPow]
    | succ k =>
      have hd : 2 ≤ (2 : ℝ) ^ (k + 1 + 1) - 1 := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show 2 ≤ k + 1 + 1 by omega)
        linarith
      have hp : 0 < (2 : ℝ) ^ (k + 1 + 1) - 1 := by linarith
      rw [eulerCoeff_succ, abs_div, abs_neg, abs_of_pos hp]
      calc
        _ ≤ |eulerCoeff (k + 1)| / 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hd
        _ ≤ 2 * halfPow (k + 1) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = 2 * halfPow (k + 1 + 1) := by rw [halfPow_step (k + 1)]; ring

private theorem eulerSum_succ (L : ℕ) (x : ℝ) :
    eulerSum (L + 1) x = eulerSum L x + eulerCoeff (L + 1) * x ^ (L + 1) := by
  unfold eulerSum
  rw [Finset.sum_range_succ]

private theorem eulerSum_step (L : ℕ) (x : ℝ) :
    eulerSum L (2 * x) = (1 - x) * eulerSum L x + eulerCoeff L * x ^ (L + 1) := by
  induction L with
  | zero => simp [eulerSum, eulerCoeff]
  | succ L ih =>
    have hp : 0 < (2 : ℝ) ^ (L + 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero L))
    have hc : eulerCoeff (L + 1) * (2 ^ (L + 1) - 1) = -eulerCoeff L := by
      rw [eulerCoeff_succ, div_mul_cancel₀ _ hp.ne']
    rw [eulerSum_succ, eulerSum_succ, ih, mul_pow]
    linear_combination x ^ (L + 1) * hc

private theorem eulerProd_bound (n : ℕ) : |eulerProd n| ≤ 1 := by
  have h (i : ℕ) : 0 ≤ 1 - halfPow (i + 1) := sub_nonneg.mpr (halfPow_le_one _)
  have hn : 0 ≤ eulerProd n := Finset.prod_nonneg fun i _ => h i
  rw [abs_of_nonneg hn]
  exact Finset.prod_le_one (fun i _ => h i) fun i _ => sub_le_self _ (halfPow_nonneg _)

private theorem euler_finite_bound (L n : ℕ) :
    |eulerSum L 1 - eulerProd n * eulerSum L (halfPow n)| ≤
      |eulerCoeff L| * (1 - halfPow n) := by
  induction n with
  | zero => simp [eulerProd, halfPow]
  | succ n ih =>
    have hs := eulerSum_step L (halfPow (n + 1))
    rw [← halfPow_step n] at hs
    have he :
        eulerSum L 1 - eulerProd (n + 1) * eulerSum L (halfPow (n + 1)) =
          (eulerSum L 1 - eulerProd n * eulerSum L (halfPow n)) +
            eulerProd n * (eulerCoeff L * halfPow (n + 1) ^ (L + 1)) := by
      rw [hs]
      unfold eulerProd
      rw [Finset.prod_range_succ]
      ring
    have hq := halfPow_nonneg (n + 1)
    have herr :
        |eulerProd n * (eulerCoeff L * halfPow (n + 1) ^ (L + 1))| ≤
          |eulerCoeff L| * halfPow (n + 1) := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hq]
      exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (pow_nonneg hq _))
        (eulerProd_bound n)).trans (mul_le_mul_of_nonneg_left
          (pow_le_of_le_one hq (halfPow_le_one _) (Nat.succ_ne_zero L)) (abs_nonneg _))
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add ih herr).trans ?_)
    rw [halfPow_step n]
    exact le_of_eq (by ring)

private theorem eulerProd_limit :
    Tendsto eulerProd atTop (𝓝 (∏' i : ℕ, (1 - halfPow (i + 1)))) := by
  have hs : Summable (fun i : ℕ => halfPow (i + 1)) := by
    simp only [halfPow, pow_succ]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_right _
  have hm : Multipliable (fun i : ℕ => 1 - halfPow (i + 1)) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg
  exact hm.hasProd.tendsto_prod_nat

private theorem eulerSum_limit (L : ℕ) :
    Tendsto (fun n => eulerSum L (halfPow n)) atTop (𝓝 1) := by
  have hz : eulerSum L 0 = 1 := by
    induction L with
    | zero => simp [eulerSum, eulerCoeff]
    | succ L ih => rw [eulerSum_succ, ih, zero_pow (Nat.succ_ne_zero L), mul_zero, add_zero]
  have hc : Continuous (eulerSum L) := by
    unfold eulerSum
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow j)
  simpa only [Function.comp_def, hz] using (hc.tendsto 0).comp halfPow_limit

private theorem euler_error (L : ℕ) :
    |eulerSum L 1 - ∏' i : ℕ, (1 - halfPow (i + 1))| ≤ 2 * halfPow L := by
  have h := eulerProd_limit.mul (eulerSum_limit L)
  rw [mul_one] at h
  refine le_of_tendsto' ((tendsto_const_nhds (x := eulerSum L 1)).sub h).abs fun n => ?_
  exact (euler_finite_bound L n).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (halfPow_nonneg n))).trans
      (eulerCoeff_bound L))

private theorem euler_limit :
    Tendsto (fun L => eulerSum L 1) atTop (𝓝 (∏' i : ℕ, (1 - halfPow (i + 1)))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) euler_error
    (by simpa only [mul_zero] using halfPow_limit.const_mul 2)

end

theorem OMA.solution : OMA.R_arxiv_2608_00387_R2.H3 := by
  unfold OMA.R_arxiv_2608_00387_R2.H3
  simpa only [eulerSum, one_pow, mul_one, eulerCoeff, halfPow, one_div_pow] using euler_limit
