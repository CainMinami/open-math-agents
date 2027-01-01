import OMAStatements.S_mse_4263930_c2

theorem OMA.solution : type_of% @OMA.S_mse_4263930_c2.main := by
  intro p k m r t hn _ _ _ _ _ _ ht he
  have hm : Odd m := by
    rw [sq] at hn
    exact (Nat.odd_mul.mp (Nat.odd_mul.mp hn).2).1
  constructor
  · rintro ⟨ha, hb⟩
    have h : m + 2 ≤ t := by
      obtain ⟨i, hi⟩ := hm
      obtain ⟨j, hj⟩ := ht
      omega
    rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    nlinarith only [he, Nat.mul_le_mul_left (m + 2^r) h]
  · rintro ⟨ha, hb⟩
    rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    nlinarith only [he, Nat.mul_le_mul_left (m + t) (show m + 1 ≤ 2^r from hb)]
