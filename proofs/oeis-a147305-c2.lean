import OMAStatements.S_oeis_a147305_c2

open OMA.S_oeis_a147305_c2

private theorem high : 1 < merit 1 2303 := by
  have h : rad (1 * 2303 * (1 + 2303)) = 1974 := by decide +kernel
  unfold merit
  rw [h]
  norm_num
  exact (one_lt_div (Real.log_pos (by norm_num))).2
    (Real.log_lt_log (by norm_num) (by norm_num))

theorem OMA.solution : type_of% @OMA.S_oeis_a147305_c2.main := by
  constructor
  · refine ⟨⟨⟨⟨0, 0, by decide⟩, by decide, by decide, by decide⟩, ?_⟩, rfl⟩
    rintro d x ⟨⟨i, j, rfl⟩, hx, _⟩ hd
    have h : 6 ≤ 6 * 2^i * 3^j :=
      Nat.le_trans (Nat.le_mul_of_pos_right 6 (by positivity))
        (Nat.le_mul_of_pos_right _ (by positivity))
    dsimp only at hd
    omega
  intro abc
  have hw : eligible 2304 1 := ⟨⟨7, 1, by decide⟩, by decide, by decide, by decide⟩
  have hf := abc (merit 1 2303 - 1) (sub_pos.mpr high)
  have small := (Set.finite_Iic (2304 : ℕ)).prod (Set.finite_Iic (2304 : ℕ))
  refine ((small.image (fun p => (p, p.1 - p.2))).union
    (hf.image (fun p => ((p.1 + p.2, p.1), p.2)))).subset ?_
  rintro ⟨⟨c, a⟩, b⟩ ⟨⟨⟨_, ha, hac, hc⟩, hr⟩, hb⟩
  change b = c - a at hb
  subst b
  dsimp only at ha hac hr hc
  by_cases h : c ≤ 2304
  · exact Or.inl ⟨(c, a), ⟨h, show a ≤ 2304 by omega⟩, rfl⟩
  have hm : merit 1 2303 < merit a (c - a) :=
    hr 2304 1 hw (Or.inl (by omega))
  right
  refine ⟨(a, c - a), ⟨ha, by change 0 < c - a; omega, hc, ?_⟩, ?_⟩
  · change 1 + (merit 1 2303 - 1) < merit a (c - a)
    linarith
  · simp [Nat.add_sub_of_le (show a ≤ c by omega)]
