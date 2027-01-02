import OMAReductions.R_Erdos935_erdos_935_parts_i_R4

-- Credit: @Qwert-ly

section

open Classical

private theorem erdos935_B_two_dvd (M : ℕ) : Erdos367.B 2 M ∣ M := by
  by_cases hM : M = 0
  · subst M
    exact dvd_zero _
  unfold Erdos367.B
  refine ⟨∏ p ∈ M.factorization.support with ¬ 2 ≤ M.factorization p,
    p ^ M.factorization p, ?_⟩
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_factorization_pow_eq_self hM).symm

private theorem erdos935_pair_prod (n : ℕ) :
    (∏ m ∈ Finset.Icc n (n + 1), m) = n * (n + 1) := by
  have hIcc : Finset.Icc n (n + 1) = {n, n + 1} := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  simp [hIcc]

end

open Filter

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_i_R4.H1 := by
  intro ε hε _
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually (eventually_gt_atTop 2)]
    with n hn hpow
  have hnpos : 0 < n := hn
  have hprod : 0 < n * (n + 1) := Nat.mul_pos hnpos (Nat.succ_pos n)
  have hB := Nat.le_of_dvd hprod (erdos935_B_two_dvd (n * (n + 1)))
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hnR
  rw [erdos935_pair_prod n]
  calc
    (Erdos367.B 2 (n * (n + 1)) : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast hB
    _ ≤ (n : ℝ) * ((n : ℝ) + (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hnR) hx.le
    _ = (n : ℝ) ^ 2 * 2 := by ring
    _ < (n : ℝ) ^ 2 * (n : ℝ) ^ ε := mul_lt_mul_of_pos_left hpow (pow_pos hx _)
    _ = (n : ℝ) ^ (2 + ε) := by rw [Real.rpow_add hx, Real.rpow_two]
