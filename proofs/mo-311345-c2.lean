import OMAStatements.S_mo_311345_c2

open Polynomial OMA.S_mo_311345_c2

theorem OMA.solution : type_of% @OMA.S_mo_311345_c2.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm]
    exact monic_X_pow_add (by norm_num : (1 : ℤ[X]).degree < 2)
  · rw [add_comm]
    compute_degree!
  · intro k
    have hpow : (1 + X ^ 2 : ℤ[X]) ^ n =
        ∑ j ∈ Finset.range (n + 1), C (n.choose j : ℤ) * X ^ (2 * (n - j)) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, one_mul, ← pow_mul, mul_comm]
      simp [C_eq_natCast]
    rw [hpow, P]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun j hj => ?_) (fun j hj => ?_)
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
      rw [if_neg (by omega), mul_zero]
    · rw [Finset.mem_range] at hj
      have heq : (k = n - 2 * j) ↔ (n + k = 2 * (n - j)) := by omega
      simp only [heq]
