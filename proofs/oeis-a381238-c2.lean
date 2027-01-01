import OMAStatements.S_oeis_a381238_c2

open OMA.S_oeis_a381238_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a381238_c2.main := by
  intro R _ _ _ c b a hc hb hstep hfloor
  have hzero : ∀ n, a n = 0 ↔ ∃ m, n = m + 1 ∧ c (b m) = 0 := by
    intro n
    cases n with
    | zero =>
      constructor
      · intro ha
        have h := (hfloor 0).2
        rw [ha, hb, Nat.cast_zero, zero_add] at h
        exact (lt_irrefl _ h).elim
      · rintro ⟨m, hm, _⟩
        exact (Nat.noConfusion hm)
    | succ m =>
      change a (m + 1) = 0 ↔ ∃ k, m + 1 = k + 1 ∧ c (b k) = 0
      rcases hstep m with ⟨hp, hz⟩ | hrec
      · have ha : a (m + 1) = 0 := by
          have h := (hfloor (m + 1)).1
          rw [hz, ← Nat.cast_zero (R := R)] at h
          exact Nat.le_zero.mp (Nat.cast_le.mp h)
        exact ⟨fun _ => ⟨m, rfl, hp⟩, fun _ => ha⟩
      · constructor
        · intro ha
          have hlt := (hfloor (m + 1)).2
          rw [ha, Nat.cast_zero, zero_add] at hlt
          have hmul := mul_lt_mul_of_pos_right hlt (show 0 < c (b m)^2 from
            lt_of_le_of_ne (sq_nonneg _) (by
              intro hz
              rw [← hz, mul_zero] at hrec
              exact zero_ne_one hrec))
          rw [hrec, one_mul] at hmul
          exact (not_lt_of_ge (hc _) hmul).elim
        · rintro ⟨k, hk, hp⟩
          have hm : m = k := Nat.succ.inj hk
          subst k
          rw [hp, zero_pow (by decide), mul_zero] at hrec
          exact (zero_ne_one hrec).elim
  refine ⟨hzero, ?_⟩
  intro hp hall
  obtain ⟨n, hn⟩ := hall 0
  obtain ⟨m, _, hm⟩ := (hzero n).mp hn
  exact hp m hm
