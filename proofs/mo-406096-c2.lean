import OMAStatements.S_mo_406096_c2
open ArithmeticFunction Filter OMA.S_mo_406096_c2
open scoped ArithmeticFunction.sigma

theorem OMA.solution : type_of% @OMA.S_mo_406096_c2.main := by
  intro p k m hp _ hk hc ho hperf
  have pp := hp.pos
  have hn : 0 < p ^ k * m ^ 2 := by obtain ⟨a, ha⟩ := ho; omega
  have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hperf
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime
    ((hc.pow_left k).pow_right 2)] at hs
  have he : I (p ^ k) * I (m ^ 2) = 2 := by
    unfold I
    rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, hs, Nat.cast_mul,
      Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity)]
  have ip : I p = ((p : ℝ) + 1) / p := by
    have h := sigma_apply_prime_pow (k := 1) (i := 1) hp
    simp [Finset.sum_range_succ] at h
    simp [I, h, add_comm]
  have pos : 0 < I p := by rw [ip]; positivity
  have strict : 1 < k → 1 < I (p ^ k) / I p := by
    intro h
    rw [one_lt_div pos, ip]
    obtain ⟨t, ht⟩ : ∃ t, k = t + 1 + 1 := ⟨k - 2, by omega⟩
    rw [ht, I, sigma_apply_prime_pow hp]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [mul_one, Nat.cast_add, Nat.cast_pow]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hz : 0 < ∑ j ∈ Finset.range (t + 1), p ^ j :=
      Finset.sum_pos (fun _ _ => by positivity) (Finset.nonempty_range_iff.mpr (by omega))
    have hz' : 0 < (↑(∑ j ∈ Finset.range (t + 1), p ^ j) : ℝ) := by exact_mod_cast hz
    simp only [pow_succ]
    linarith only [mul_pos hz' (show (0 : ℝ) < p by positivity)]
  have weak : 1 ≤ I (p ^ k) / I p := by
    by_cases h : k = 1
    · simp [h, pos.ne']
    exact (strict (by omega)).le
  have base : 2 * (p : ℝ) / (p + 1) = 2 / I p := by
    rw [ip, div_div_eq_mul_div]
  have eq : I (m ^ 2) = 2 / I (p ^ k) :=
    (eq_div_iff (pos.trans_le ((le_div_iff₀ pos).mp weak |>.trans' (one_mul _).ge)).ne').mpr
      (by rwa [mul_comm])
  refine ⟨?_, ?_, fun h => Tendsto.const_mul_atTop (by positivity)
    (tendsto_pow_atTop_atTop_of_one_lt (strict h))⟩
  · intro n
    have hb : 2 * (p : ℝ) / (p + 1) ≤ B p k n :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ weak)
    refine ⟨le_trans ?_ hb, hb⟩
    rw [eq, base]
    exact div_le_div_of_nonneg_left (by norm_num) pos (by simpa using (le_div_iff₀ pos).mp weak)
  · intro h n
    rw [B, base, eq, h, pow_one, div_self pos.ne', one_pow, mul_one]
