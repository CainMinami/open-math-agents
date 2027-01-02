import OMAStatements.S_mo_495186_c2

open OMA.S_mo_495186_c2

theorem OMA.solution : type_of% @OMA.S_mo_495186_c2.main := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Alt]
  · norm_num [Good, Alt]
  · norm_num [Good, Alt]
  · decide
  · decide
  · decide
  · intro a b c h
    have he := h.1.2.2.2.2.2.2
    have hd : (3 : ℤ) ∣ 400 * (a : ℤ) ^ 4 := by
      rw [← he]
      exact ⟨3 * (4 * (a : ℤ) ^ 2 * b ^ 2 - ((c : ℤ) ^ 2 - a ^ 2 - b ^ 2) ^ 2), by ring⟩
    have hn : 3 ∣ 400 * a ^ 4 := by exact_mod_cast hd
    exact Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hn).resolve_left (by decide))
  · intro a b c k hk h
    rcases h with ⟨⟨ha, hb, hc, hab, hbc, hac, he⟩, ho⟩
    refine ⟨⟨Nat.mul_pos hk ha, Nat.mul_pos hk hb, Nat.mul_pos hk hc,
      ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left hab hk
    · rw [← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left hbc hk
    · rw [← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left hac hk
    · push_cast
      calc
        _ = (k : ℤ) ^ 4 *
            (9 * (4 * (a : ℤ) ^ 2 * b ^ 2 - ((c : ℤ) ^ 2 - a ^ 2 - b ^ 2) ^ 2)) := by ring
        _ = _ := by rw [he]; ring
    · rw [mul_pow, mul_pow, mul_pow, ← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left ho (pow_pos hk _)
