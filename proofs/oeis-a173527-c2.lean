import OMAStatements.S_oeis_a173527_c2

open OMA.S_oeis_a173527_c2

private theorem fixedWord (b : ℕ) (hb : 2 ≤ b) : Fixed b (word b) := by
  refine ⟨by simp [word], ?_⟩
  intro n
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    unfold pref at *
    rw [List.range_succ, List.map_append, List.flatMap_append, ih,
      Nat.mul_succ, List.range_add, List.map_append]
    simp only [List.map_singleton, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, block, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    have h := List.mem_range.mp hr
    change word b n + r = word b (b * n + r)
    by_cases hz : r ≠ 0 ∨ n ≠ 0
    · unfold word
      rw [Nat.add_comm (b * n), Nat.digits_add b hb r n h hz, List.sum_cons]
      omega
    · push Not at hz
      simp [hz.1, hz.2]

private theorem uniqueWord (b : ℕ) (hb : 2 ≤ b) (w : ℕ → ℕ)
    (hw : Fixed b w) : w = word b := by
  have eq : ∀ n, pref w n = pref (word b) n := by
    intro n
    induction n with
    | zero => simp [pref]
    | succ n ih =>
      by_cases hn : n = 0
      · subst n
        simp [pref, List.range_succ, hw.1, word]
      have h : pref w (b*n) = pref (word b) (b*n) := by
        rw [← hw.2, ← (fixedWord b hb).2, ih]
      have le : n+1 ≤ b*n := by
        have := Nat.mul_le_mul_right n hb
        omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
      rw [hk] at h
      unfold pref at *
      rw [List.range_add, List.map_append, List.map_append] at h
      have t := congrArg (List.take (n+1)) h
      simpa [List.take_append_of_le_length, List.length_map] using t
  funext i
  have e := eq (i+1)
  unfold pref at e
  simpa [List.range_succ] using congrArg List.getLast? e

theorem OMA.solution : type_of% @OMA.S_oeis_a173527_c2.main := by
  refine ⟨fixedWord 7 (by decide), fun b hb w => ⟨uniqueWord b hb w, ?_⟩⟩
  rintro rfl
  exact fixedWord b hb
