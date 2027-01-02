import OMAStatements.S_oeis_a288742_c2

open OMA.S_oeis_a288742_c2

private def u5 : List Bool := [false, true, false, true, true]

private lemma scan4_p6 (t : List Bool) :
    ∃ v, scan (scan (scan (scan (u5 ++ false :: t)))) = u5 ++ false :: v := by
  simp only [u5, List.cons_append, List.nil_append, scan]
  exact ⟨_, rfl⟩

private lemma word_4k3_prefix (k : ℕ) :
    ∃ v, word (4 * k + 3) = u5 ++ false :: v := by
  induction k with
  | zero => exact ⟨[false, false], rfl⟩
  | succ k ih =>
    rcases ih with ⟨v, hv⟩
    have hstep : word (4 * (k + 1) + 3) =
        scan (scan (scan (scan (word (4 * k + 3))))) := by
      have : 4 * (k + 1) + 3 = 4 * k + 3 + 4 := by omega
      rw [this]
      rfl
    rw [hstep, hv]
    exact scan4_p6 v

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288742_c2.main) := by
  rintro ⟨_, _, _, h4⟩
  have hocc : occurrence 3 6 :=
    ⟨0, fun k _ => ⟨u5, (word_4k3_prefix k).choose, (word_4k3_prefix k).choose_spec,
      by decide, by decide⟩⟩
  have hb := (h4 3 6 (by omega) hocc).1
  norm_num at hb
