import OMAStatements.S_oeis_a268399_c2

open OMA.S_oeis_a268399_c2

set_option maxHeartbeats 4000000 in

private theorem large (k : ℕ) : third (k+7) = 0 ∧ second (k+7) = 0 := by
  unfold third second a
  simp only [Nat.add_assoc, Nat.reduceAdd,
    (show k+7-1 = k+6 by omega),
    (show k+7-2 = k+5 by omega),
    (show k+7-3 = k+4 by omega),
    (show k+6-1 = k+5 by omega),
    (show k+6-2 = k+4 by omega),
    (show k+5-1 = k+4 by omega),
    (show k+5-2 = k+3 by omega),
    (show k+4-1 = k+3 by omega),
    (show k+4-2 = k+2 by omega),
    if_neg (show ¬ k+4 < 4 by omega),
    if_neg (show ¬ k+5 < 4 by omega),
    if_neg (show ¬ k+6 < 4 by omega),
    if_neg (show ¬ k+7 < 4 by omega)]
  simp only [s, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  constructor <;> field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a268399_c2.main := by
  intro n hn
  by_cases h : n < 7
  · interval_cases n <;> norm_num [third, second, a, s]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ n by omega)
  rw [Nat.add_comm 7 k]
  exact ⟨iff_of_true (large k).1 (by omega), iff_of_true (large k).2 (by omega)⟩
