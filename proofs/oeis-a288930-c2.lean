import OMAStatements.S_oeis_a288930_c2

open Filter OMA.S_oeis_a288930_c2

private theorem stablePrefix (k : ℕ) : ∃ l, iter (k + 1) = 1 :: 0 :: 0 :: l := by
  induction k with
  | zero => exact ⟨[0], rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    rw [iter, hl]
    exact ⟨1 :: 1 :: step (0 :: l), rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288930_c2.main) := by
  rintro ⟨a, ha, ht, m, hm⟩
  have hlim : (3 : ℝ) ≤ m := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (sub_pos.mp (hm n hn).1).le
  obtain ⟨k, hk, he⟩ := ((eventually_ge_atTop (1 : ℕ)).and (ha 1)).exists
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨l, hl⟩ := stablePrefix k
    rw [hl] at he
    change some 3 = some (a 2) at he
    have h := (hm 2 (by decide)).2
    rw [← Option.some.inj he] at h
    norm_num at h
    linarith
