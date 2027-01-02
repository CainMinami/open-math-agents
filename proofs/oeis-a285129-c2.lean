import OMAStatements.S_oeis_a285129_c2

open OMA.S_oeis_a285129_c2

private theorem extendsWord (k : ℕ) : ∃ t, oddWord (k+1) = oddWord k ++ t := by
  induction k with
  | zero => exact ⟨[1,0,1,0,1,0,0,0,0,0,1,0], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(t.flatMap sigma).flatMap sigma, ?_⟩
    conv_lhs => rw [oddWord, ht, List.flatMap_append, List.flatMap_append]
    rfl

private theorem prefixWord (k : ℕ) : ∃ t, oddWord (k+1) = oddWord 1 ++ t := by
  induction k with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := extendsWord (k+1)
    exact ⟨s ++ t, by rw [ht, hs, List.append_assoc]⟩

private theorem fourth : a 4 = 8 := by
  have h : reaches 4 8 := ⟨1, by decide⟩
  apply le_antisymm (Nat.sInf_le (s := {i | reaches 4 i}) h)
  suffices lower : ∀ i, reaches 4 i → 8 ≤ i from
    lower _ (Nat.sInf_mem (show {i | reaches 4 i}.Nonempty from ⟨8, h⟩))
  intro i hreach
  obtain ⟨k, hk⟩ := hreach
  by_contra! hi
  cases k with
  | zero => interval_cases i <;> revert hk <;> decide
  | succ k =>
    obtain ⟨t, ht⟩ := prefixWord k
    rw [ht, List.take_append_of_le_length (show i ≤ (oddWord 1).length from
      le_trans hi.le (by decide : 8 ≤ (oddWord 1).length))] at hk
    interval_cases i <;> revert hk <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285129_c2.main) := by
  rintro ⟨r, _, hr, h⟩
  have hl := (h 4 (by decide)).1
  rw [fourth] at hl
  norm_num at hl
  linarith
