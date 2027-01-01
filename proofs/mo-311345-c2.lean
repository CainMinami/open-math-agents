import OMAStatements.S_mo_311345_c2

open Polynomial OMA.S_mo_311345_c2

theorem OMA.solution : type_of% @OMA.S_mo_311345_c2.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm]
    exact monic_X_pow_add (by simp)
  · rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by simp)]
    simp
  intro k
  unfold P
  rw [add_pow, finsetSum_coeff, finsetSum_coeff]
  trans ∑ j ∈ Finset.range (n / 2 + 1),
    ((1 : ℤ[X]) ^ j * (X ^ 2) ^ (n - j) * (n.choose j : ℤ[X])).coeff (n + k)
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [one_pow, one_mul, ← pow_mul, mul_comm _ (↑(n.choose j) : ℤ[X]),
      ← map_natCast C, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs <;> first | rfl | omega
  · apply Finset.sum_subset (Finset.range_mono (by omega : n / 2 + 1 ≤ n + 1))
    intro j hj h
    simp only [Finset.mem_range] at hj h
    rw [one_pow, one_mul, ← pow_mul, mul_comm, ← map_natCast C, coeff_C_mul_X_pow]
    split <;> first | rfl | omega
