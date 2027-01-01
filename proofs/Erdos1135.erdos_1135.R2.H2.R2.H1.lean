import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R2

-- The two bounds are incompatible throughout the specified interval.
private def lower (s : ℕ) := s * 15849625 / 10000000

private theorem bounds (s : ℕ) (a : 95 ≤ s) (b : s ≤ 134) :
    2 ^ lower s ≤ 3 ^ s ∧ 6145 ^ s < 2 ^ (lower s + 1) * 2048 ^ s := by
  interval_cases s <;> decide +kernel
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R2.H1 := by
  intro k n S _ _ a b h3 h
  obtain ⟨u, v⟩ := bounds S.card a b
  have hk : lower S.card < k := by
    by_contra! he
    exact not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) he).trans u) h3
  exact (not_lt_of_ge h (v.trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)))).elim
