import OMAStatements.S_oeis_a266794_c2

open OMA.S_oeis_a266794_c2

private lemma row_0 (i : ℤ) : row 0 i = if i = 0 then true else false := by
  simp only [row]
  split_ifs with h <;> simp [h]

private lemma row_1 (i : ℤ) : row 1 i = if i = -1 then false else true := by
  rw [row, row_0, row_0, row_0]
  split_ifs <;> simp [rule] <;> omega

private lemma row_2 (i : ℤ) : row 2 i = if i = -1 ∨ i = 0 then true else false := by
  rw [row, row_1, row_1, row_1]
  split_ifs <;> simp [rule] <;> omega

private lemma row_3 (i : ℤ) : row 3 i = if i = -2 ∨ i = 0 then false else true := by
  rw [row, row_2, row_2, row_2]
  split_ifs <;> simp [rule] <;> omega

private lemma row_4 (i : ℤ) :
    row 4 i = if i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 then true else false := by
  rw [row, row_3, row_3, row_3]
  split_ifs <;> simp [rule] <;> omega

private lemma row_5 (i : ℤ) :
    row 5 i = if i = -3 ∨ i = -1 ∨ i = 0 ∨ i = 1 then false else true := by
  rw [row, row_4, row_4, row_4]
  split_ifs <;> simp [rule] <;> omega

private lemma row_6 (i : ℤ) :
    row 6 i = if i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 2 then true else false := by
  rw [row, row_5, row_5, row_5]
  split_ifs <;> simp [rule] <;> omega

private lemma row_7 (i : ℤ) :
    row 7 i = if i = -4 ∨ i = -2 ∨ i = -1 ∨ i = 0 then false else true := by
  rw [row, row_6, row_6, row_6]
  split_ifs <;> simp [rule] <;> omega

private lemma row_8 (i : ℤ) :
    row 8 i = if i = -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 1 then true else false := by
  rw [row, row_7, row_7, row_7]
  split_ifs <;> simp [rule] <;> omega

private lemma filter_4 (inst : DecidablePred fun i : ℤ => row 4 i = false) :
    @Finset.filter ℤ (fun i => row 4 i = false) inst (Finset.Icc (-((4 : ℕ) : ℤ)) ((4 : ℕ) : ℤ)) =
      ({-4, -3, 2, 3, 4} : Finset ℤ) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, row_4]
  split_ifs <;> simp <;> omega

private lemma filter_6 (inst : DecidablePred fun i : ℤ => row 6 i = false) :
    @Finset.filter ℤ (fun i => row 6 i = false) inst (Finset.Icc (-((6 : ℕ) : ℤ)) ((6 : ℕ) : ℤ)) =
      ({-6, -5, -4, 1, 3, 4, 5, 6} : Finset ℤ) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, row_6]
  split_ifs <;> simp <;> omega

private lemma filter_8 (inst : DecidablePred fun i : ℤ => row 8 i = false) :
    @Finset.filter ℤ (fun i => row 8 i = false) inst (Finset.Icc (-((8 : ℕ) : ℤ)) ((8 : ℕ) : ℤ)) =
      ({-8, -7, -6, -5, 0, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, row_8]
  split_ifs <;> simp <;> omega

private lemma a_4 : a 4 = 5 := by
  unfold a
  rw [filter_4]
  decide

private lemma a_6 : a 6 = 8 := by
  unfold a
  rw [filter_6]
  decide

private lemma a_8 : a 8 = 12 := by
  unfold a
  rw [filter_8]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266794_c2.main) := by
  rintro ⟨_, hrec, _⟩
  have h8 := hrec 8 (by omega)
  rw [show (8 : ℕ) - 2 = 6 from rfl, show (8 : ℕ) - 4 = 4 from rfl, a_8, a_6, a_4] at h8
  omega
