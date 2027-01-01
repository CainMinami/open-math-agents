import OMAStatements.S_oeis_a383229_c2

open OMA.S_oeis_a383229_c2

private theorem num_bound {n u v : ℕ} (h : PiNumerators n u v) : 3 ≤ v := by
  induction h with
  | start => exact Nat.le_floor (by norm_num; exact Real.pi_gt_three.le)
  | step _ _ ha _ ih =>
    exact ih.trans ((Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_left _ _))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383229_c2.main) := by
  intro h
  have h₁ : IsRecordLow 1 := by
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [pow_one, pow_zero, Nat.cast_one, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by norm_num) (by linarith [Real.pi_gt_three]))]
    exact Real.sin_lt (by norm_num)
  obtain ⟨m, p, hm, ⟨n, u, v, hv, hp⟩, he⟩ :=
    h 0 1 (by decide) (by intro j hj; omega) h₁ (by intro j hj hk; omega)
  have hlow : 3 ≤ p := by
    rcases hp with rfl | ⟨t, c, _, hc, _, rfl⟩
    · exact num_bound hv
    · exact (num_bound hv).trans ((Nat.le_mul_of_pos_left _ hc).trans (Nat.le_add_left _ _))
  have := Nat.le_mul_of_pos_left p hm
  omega
