import OMAStatements.S_oeis_a137777_c2

open OMA.S_oeis_a137777_c2 Finset Polynomial

private theorem row (m : ℕ) :
    ∑ k ∈ range (m+1), (Polynomial.bernoulli m).coeff k = bernoulli' m := by
  rw [← bernoulli_eval_one m]
  conv_rhs => rw [bernoulli_def, eval_finsetSum]
  apply sum_congr rfl
  intro k hk
  simp [coeff_bernoulli, mem_range_succ_iff.mp hk]

theorem OMA.solution : type_of% @OMA.S_oeis_a137777_c2.main := by
  let b : PowerSeries ℚ[X] := PowerSeries.mk fun m =>
    (1 / m.factorial : ℚ) • Polynomial.bernoulli m
  have hb : Generates b := by
    simpa [Generates, b] using (bernoulli_generating_function (X : ℚ[X]))
  have hn : PowerSeries.exp ℚ[X] - 1 ≠ 0 := by
    intro h
    have e := congrArg (PowerSeries.coeff 1) (sub_eq_zero.mp h)
    norm_num [PowerSeries.coeff_exp, PowerSeries.coeff_one] at e
  have unique : ∀ p, Generates p → p = b := fun p hp =>
    mul_right_cancel₀ hn (Eq.trans hp (Eq.symm hb))
  refine ⟨⟨b, hb, unique⟩, ?_⟩
  intro p hp n
  rw [unique p hp]
  simp only [entry, b, PowerSeries.coeff_mk, coeff_smul, smul_eq_mul,
    ← Finset.mul_sum, row (n+1)]
  rw [Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  cases n with
  | zero => norm_num [target, bernoulli'_one, Nat.factorial]
  | succ n =>
    rw [target, if_neg (by omega), if_neg (by omega), show n + 1 + 2 - 1 = n + 1 + 1 by omega,
      bernoulli_eq_bernoulli'_of_ne_one (by omega)]
    field_simp
    <;> ring
