import OMAReductions.R_oeis_a005669_R2

/-
Proof of `oeis-a005669.R2.H1`: logarithmic rank comparison for primes,
`Real.log (j + 1) / Real.log (Nat.nth Nat.Prime j) → 1` as `j → ∞`.

Method:
- Upper bound `≤ 1`: `j + 1 < j + 2 ≤ Nat.nth Nat.Prime j` (`Nat.add_two_le_nth_prime`),
  so `log (j + 1) ≤ log p_j`.
- Lower bound `→ 1`: Chebyshev's lower bound `Chebyshev.pi_ge` gives
  `p_j * log 2 - log (p_j + 1) ≤ (j + 1) * log p_j`, so for large `j`
  `(log 2 / 2) * p_j ≤ (j + 1) * log p_j`. Taking logarithms and dividing by `log p_j`
  yields `1 + log (log 2 / 2) / log p_j - log (log p_j) / log p_j ≤ log (j + 1) / log p_j`.
- Squeeze theorem (`tendsto_of_tendsto_of_tendsto_of_le_of_le'`).
-/

namespace OMA.P_oeis_a005669_R2_H1

open Filter Topology

private lemma log_rank_div_log_prime_tendsto_one : OMA.R_oeis_a005669_R2.H1 := by
  let p : ℕ → ℝ := fun j => (Nat.nth Nat.Prime j : ℝ)
  have hp_atTop : Tendsto p atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hlogp_atTop : Tendsto (fun j => Real.log (p j)) atTop atTop :=
    Real.tendsto_log_atTop.comp hp_atTop
  have hlog_div_id : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  let c : ℝ := Real.log 2 / 2
  have hc_pos : 0 < c := half_pos (Real.log_pos (by norm_num))
  have htail : Tendsto (fun j => Real.log (p j + 1) / (p j + 1)) atTop (𝓝 0) :=
    hlog_div_id.comp (tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) hp_atTop)
  have hlower_lim : Tendsto (fun j =>
      1 + Real.log c / Real.log (p j) - Real.log (Real.log (p j)) / Real.log (p j))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun j => Real.log c / Real.log (p j)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogp_atTop
    have h2 : Tendsto (fun j => Real.log (Real.log (p j)) / Real.log (p j)) atTop (𝓝 0) :=
      hlog_div_id.comp hlogp_atTop
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [htail.eventually (gt_mem_nhds (half_pos hc_pos))] with j hj
    have hpj_gt1 : 1 < p j := by
      dsimp only [p]
      exact_mod_cast (Nat.prime_nth_prime j).one_lt
    have hpj_pos : 0 < p j := zero_lt_one.trans hpj_gt1
    have hlogp_pos : 0 < Real.log (p j) := Real.log_pos hpj_gt1
    have hpi : Nat.primeCounting (Nat.nth Nat.Prime j) = j + 1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime j
    have hcheb := Chebyshev.pi_ge (Nat.nth Nat.Prime j)
    rw [hpi, Nat.cast_add, Nat.cast_one] at hcheb
    have hcheb' : p j * Real.log 2 - Real.log (p j + 1) ≤ ((j : ℝ) + 1) * Real.log (p j) :=
      (div_le_iff₀ hlogp_pos).mp hcheb
    have hlog_small : Real.log (p j + 1) < (c / 2) * (p j + 1) :=
      (div_lt_iff₀ (by linarith)).mp hj
    have hprod_le : c * p j ≤ ((j : ℝ) + 1) * Real.log (p j) := by
      have hlog2 : Real.log 2 = 2 * c := by dsimp only [c]; ring
      rw [hlog2] at hcheb'
      nlinarith
    have hlog_le := Real.log_le_log (mul_pos hc_pos hpj_pos) hprod_le
    rw [Real.log_mul hc_pos.ne' hpj_pos.ne',
      Real.log_mul (by positivity) hlogp_pos.ne'] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hlogp_pos.le
    have hlogp_ne : Real.log (p j) ≠ 0 := hlogp_pos.ne'
    calc
      1 + Real.log c / Real.log (p j) - Real.log (Real.log (p j)) / Real.log (p j)
          = (Real.log c + Real.log (p j)) / Real.log (p j) -
            Real.log (Real.log (p j)) / Real.log (p j) := by field_simp [hlogp_ne]; ring
      _ ≤ (Real.log ((j : ℝ) + 1) + Real.log (Real.log (p j))) / Real.log (p j) -
            Real.log (Real.log (p j)) / Real.log (p j) := sub_le_sub_right hdiv _
      _ = Real.log ((j : ℝ) + 1) / Real.log (p j) := by field_simp [hlogp_ne]; ring
  · filter_upwards with j
    have hpj_gt1 : 1 < p j := by
      dsimp only [p]
      exact_mod_cast (Nat.prime_nth_prime j).one_lt
    have hlogp_pos : 0 < Real.log (p j) := Real.log_pos hpj_gt1
    refine (div_le_one hlogp_pos).mpr ?_
    refine Real.log_le_log (by positivity) ?_
    have hge := Nat.add_two_le_nth_prime j
    dsimp only [p]
    exact_mod_cast (show j + 1 ≤ Nat.nth Nat.Prime j by omega)

end OMA.P_oeis_a005669_R2_H1

theorem OMA.solution : OMA.R_oeis_a005669_R2.H1 :=
  OMA.P_oeis_a005669_R2_H1.log_rank_div_log_prime_tendsto_one
