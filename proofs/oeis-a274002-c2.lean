import OMAStatements.S_oeis_a274002_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a274002_c2.main := by
  intro p q
  constructor
  · rintro ⟨hp, hq, heq, hd⟩
    refine ⟨hp, hq, heq, fun k => ?_⟩
    rw [← pow_mul, Nat.mul_comm k, pow_mul]
    have h : 1 ≡ 4 ^ (q - 1) [MOD p] :=
      (Nat.modEq_iff_dvd' (by exact Nat.succ_le_of_lt (by positivity))).2 hd
    exact (Nat.modEq_iff_dvd' (by exact Nat.succ_le_of_lt (by positivity))).1 (by simpa using h.pow k)
  · rintro ⟨hp, hq, heq, hall⟩
    exact ⟨hp, hq, heq, by simpa using hall 1⟩
