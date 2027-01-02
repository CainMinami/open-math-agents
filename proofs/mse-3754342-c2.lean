import OMAStatements.S_mse_3754342_c2

open OMA.S_mse_3754342_c2 Filter

private lemma tailDigit (n : ℕ) : decimalDigit (1 / (5 / 2)) (n + 1 + 1) = 0 := by
  unfold decimalDigit
  have h : (1 : ℝ) / (5 / 2) * 10 ^ (n + 1 + 1) =
      ↑((4 : ℤ) * 10 ^ n * 10) := by
    push_cast
    ring
  rw [h, Int.floor_intCast]
  simp

private lemma stable (n : ℕ) : denominator 1 2 (n + 1) = 5 / 2 := by
  induction n with
  | zero => norm_num [denominator, decimalDigit]
  | succ n ih =>
    rw [denominator, ih, Nat.cast_one, tailDigit]
    norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3754342_c2.main) := by
  intro claim
  obtain ⟨L, hL, hI⟩ := claim 1 2 (by decide) (by decide) (by decide)
  have ht : Tendsto (quotient 1 2) atTop (nhds ((2 : ℝ) / 5)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm, quotient, stable]
    norm_num
  apply hI
  refine ⟨(2 : ℚ) / 5, ?_⟩
  rw [tendsto_nhds_unique hL ht]
  norm_num
