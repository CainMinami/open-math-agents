import OMAReductions.R_oeis_a006562_R1

-- Credit: @marcellantal
-- Step H3 of oeis-a006562.R1: a positive count asymptotic gives infinitely many points,
-- and at x = Nat.nth P (n - 1) the count is exactly n.

open Filter Topology

theorem OMA.solution : OMA.R_oeis_a006562_R1.H3 := by
  intro P c hc h
  classical
  have hnat : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- the counting set as a finset
  have hset : ∀ m : ℕ, {p : ℕ | p ≤ m ∧ P p} = ↑((Finset.range (m + 1)).filter P) := by
    intro m
    ext p
    simp
  have hcount : ∀ m : ℕ, ({p : ℕ | p ≤ m ∧ P p}.ncard) = Nat.count P (m + 1) := by
    intro m
    rw [hset m, Set.ncard_coe_finset, Nat.count_eq_card_filter_range]
  -- P holds infinitely often
  have hinf : {p : ℕ | P p}.Infinite := by
    intro hfin
    set N : ℕ := {p : ℕ | P p}.ncard
    have hle : ∀ x : ℕ, ({p : ℕ | p ≤ x ∧ P p}.ncard : ℝ) ≤ N := by
      intro x
      have : {p : ℕ | p ≤ x ∧ P p} ⊆ {p : ℕ | P p} := fun p hp => hp.2
      exact_mod_cast Set.ncard_le_ncard this hfin
    have h0 : Tendsto (fun x : ℕ => (N : ℝ) * (Real.log x ^ 2 / x)) atTop (𝓝 0) := by
      have := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hnat).const_mul (N : ℝ)
      simpa using this
    have hz : Tendsto (fun x : ℕ => ({p : ℕ | p ≤ x ∧ P p}.ncard : ℝ) * Real.log x ^ 2 / x)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
      · filter_upwards with x
        positivity
      · filter_upwards with x
        have hnn : 0 ≤ Real.log x ^ 2 / x := by positivity
        calc ({p : ℕ | p ≤ x ∧ P p}.ncard : ℝ) * Real.log x ^ 2 / x
            = ({p : ℕ | p ≤ x ∧ P p}.ncard : ℝ) * (Real.log x ^ 2 / x) := by ring
          _ ≤ (N : ℝ) * (Real.log x ^ 2 / x) := mul_le_mul_of_nonneg_right (hle x) hnn
    have := tendsto_nhds_unique h hz
    linarith
  -- the count at the (n-1)-th point is n
  have hval : ∀ n : ℕ, 1 ≤ n → ({p : ℕ | p ≤ Nat.nth P (n - 1) ∧ P p}.ncard) = n := by
    intro n hn
    rw [hcount, Nat.count_succ, Nat.count_nth_of_infinite hinf, if_pos (Nat.nth_mem_of_infinite hinf _)]
    omega
  have hg : Tendsto (fun n : ℕ => Nat.nth P (n - 1)) atTop atTop :=
    (Nat.nth_strictMono hinf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  have hcomp := h.comp hg
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply]
  rw [hval n hn]
