import OMAStatements.S_oeis_a002126_c2

open OMA.S_oeis_a002126_c2

private theorem coeff_allowed (n : ℕ) :
    PowerSeries.coeff n (1 + primeSeries) =
      if Nat.Prime n ∨ n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · subst n
    simp [primeSeries, Nat.not_prime_zero]
  · simp [primeSeries, PowerSeries.coeff_one, h]

theorem OMA.solution : type_of% @OMA.S_oeis_a002126_c2.main := by
  ext n
  rw [PowerSeries.coeff_mk, pow_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => PowerSeries.coeff i (1 + primeSeries) * PowerSeries.coeff j (1 + primeSeries))]
  unfold count
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_allowed, coeff_allowed]
  by_cases h : Nat.Prime p ∨ p = 0 <;> simp [h]
