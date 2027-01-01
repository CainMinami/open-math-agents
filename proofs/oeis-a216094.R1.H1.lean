import OMAReductions.R_oeis_a216094_R1

open OMA.S_oeis_a216094 Filter Finset

theorem OMA.solution : OMA.R_oeis_a216094_R1.H1 := by
  unfold OMA.R_oeis_a216094_R1.H1
  intro g
  have strict := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have step (i : ℕ) : prime (i+1) + g i = prime (i+2) := by
    exact Nat.add_sub_of_le (strict (show i+1-1 < i+2-1 by omega)).le
  constructor
  · intro n
    induction n with
    | zero =>
      simp [prime,a,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three]
    | succ n ih =>
      simp only [sum_range_succ,a]
      have h := step n
      have k := step (n+1)
      obtain ⟨s,t⟩ := ih
      simp only [Nat.add_assoc,Nat.reduceAdd] at k ⊢
      rcases le_total (g n) (g (n+1)) with ge|ge
      · rw [min_eq_left ge,max_eq_right ge]
        omega
      · rw [min_eq_right ge,max_eq_left ge]
        omega
  · intro ε pos
    have ht : Tendsto (fun n : ℕ => (prime (n+2) : ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
        (show Tendsto (fun n => prime (n+2)) atTop atTop from
          (show StrictMono (fun n : ℕ => prime (n+2)) from
            fun i j ij => strict (by omega : i+2-1 < j+2-1)).tendsto_atTop)
    filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le
      (by norm_num : (0:ℝ)<1)), (Real.tendsto_log_atTop.comp ht).eventually
        (eventually_ge_atTop (7*(Real.log 4+1)/ε))] with n bound large
    let X := (prime (n+2) : ℝ)
    have hy : 0 < Real.log X := Real.log_pos (by unfold X; exact_mod_cast
      (Nat.prime_nth_prime (n+2-1)).one_lt)
    have xx : 0 < X := by unfold X; exact_mod_cast (Nat.prime_nth_prime (n+2-1)).pos
    have hπ : Nat.primeCounting (prime (n+2)) = n+2 := by
      change Nat.count Nat.Prime (prime (n+2)+1) = n+2
      rw [Nat.count_succ,prime,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
        if_pos (Nat.prime_nth_prime _)]
      omega
    rw [Nat.floor_natCast,hπ] at bound
    push_cast at bound
    have b : ((n:ℝ)+2)*Real.log X ≤ (Real.log 4+1)*X := (le_div_iff₀ hy).mp bound
    have l : 7*(Real.log 4+1) ≤ Real.log X * ε := (div_le_iff₀ pos).mp large
    change 2*((n:ℝ)+1)+5 ≤ ε*X
    apply le_of_mul_le_mul_right _ hy
    linarith [mul_le_mul_of_nonneg_right l xx.le,mul_pos hy (by positivity : 0 < (n:ℝ)+1)]

