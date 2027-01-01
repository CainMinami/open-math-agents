import OMAStatements.S_oeis_a026741_c2

open OMA.S_oeis_a026741_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a026741_c2.main := by
  intro p n hp hn
  have hc (h : ¬ p ∣ n) : n.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr h).symm
  have hf (h : ¬ p ∣ n) : n ^ (p - 1) % p = 1 :=
    Eq.trans (show n ^ (p - 1) % p = 1 % p from Nat.ModEq.pow_card_sub_one_eq_one hp (hc h))
      (show 1 % p = 1 from Nat.mod_eq_of_lt hp.one_lt)
  refine ⟨hf, ?_⟩
  have hl := Nat.gcd_mul_lcm n p
  unfold a
  by_cases h : p ∣ n
  · rw [if_pos (Nat.mod_eq_zero_of_dvd h)]
    have hz := Nat.mod_eq_zero_of_dvd (dvd_pow h (show p - 1 ≠ 0 by
      have := hp.one_lt
      omega))
    have hg := Nat.gcd_eq_right h
    rw [hg, mul_comm n p] at hl
    have he := Nat.eq_of_mul_eq_mul_left hp.pos hl
    have hd := Nat.mul_div_cancel' h
    have hq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn h) hp.pos
    rw [hz, mul_zero, add_zero, mul_one, he, hd, hg]
    exact ⟨rfl, rfl, (Nat.div_eq_of_eq_mul_left hq hd.symm).symm⟩
  · rw [if_neg (mt Nat.dvd_of_mod_eq_zero h), hf h, mul_one,
        Nat.add_sub_of_le hp.one_lt.le, Nat.mul_div_cancel _ hp.pos]
    rw [(hc h).gcd_eq_one, one_mul] at hl
    rw [hl, (hc h).gcd_eq_one, Nat.div_self hn, mul_comm n p]
    exact ⟨rfl, rfl, rfl⟩
