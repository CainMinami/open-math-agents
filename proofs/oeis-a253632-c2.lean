import OMAStatements.S_oeis_a253632_c2

open OMA.S_oeis_a253632_c2

set_option maxHeartbeats 4000000 in

private theorem witnesses : yields 30 := by
  refine ⟨11, 639517, by decide, ?_, ?_⟩
  all_goals
    refine ⟨by decide, by decide, by norm_num, ?_⟩
    intro k hk
    interval_cases k <;> norm_num

private theorem forced (d p m : ℕ) (hp : good d p) (hm : 1 < m)
    (cover : ∀ r : Fin m, r.val ≠ 0 →
      ∃ k : Fin 7, m ∣ r.val + d * 2 ^ k.val ∧ m ≤ d * 2 ^ k.val) :
    p = m := by
  by_cases h : p % m = 0
  · exact ((Nat.dvd_prime hp.2.2.1).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left
      (by omega) |>.symm
  obtain ⟨k, hd, hb⟩ := cover ⟨p % m, Nat.mod_lt _ (by omega)⟩ h
  change m ∣ p % m + d * 2 ^ k.val at hd
  have dv : m ∣ p + d * 2 ^ k.val := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd hd
  have ht := hp.1
  rcases (Nat.dvd_prime (hp.2.2.2 k.val (by omega))).mp dv with e | e <;> omega

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a253632_c2.main := by
  refine ⟨⟨by decide, witnesses⟩, ?_⟩
  rintro d ⟨hd, p, q, hpq, hp, hq⟩
  by_contra! h
  have cert : ∃ m : Fin 6, 1 < m.val ∧ ∀ r : Fin m.val, r.val ≠ 0 →
      ∃ k : Fin 7, m.val ∣ r.val + d * 2 ^ k.val ∧ m.val ≤ d * 2 ^ k.val := by
    interval_cases d <;> decide
  obtain ⟨m, hm, hc⟩ := cert
  exact hpq.ne ((forced d p m hp hm hc).trans (forced d q m hq hm hc).symm)
