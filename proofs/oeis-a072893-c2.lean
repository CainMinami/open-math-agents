import OMAStatements.S_oeis_a072893_c2

open Filter OMA.S_oeis_a072893_c2

private lemma step6_1_3 : step^[6] (1, 3) = (1, 3) := by decide

private lemma step_6m (m : ℕ) : step^[6 * m] (1, 3) = (1, 3) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 6 * (m + 1) = 6 * m + 6 by omega, Function.iterate_add_apply, step6_1_3, ih]

private lemma c_3_mod6_1 (m : ℕ) : c 3 (6 * m + 2) = 3 := by
  unfold c
  rw [show 6 * m + 2 - 1 = 1 + 6 * m by omega, Function.iterate_add_apply, step_6m]
  decide

private lemma c_3_mod6_4 (m : ℕ) : c 3 (6 * m + 5) = -3 := by
  unfold c
  rw [show 6 * m + 5 - 1 = 4 + 6 * m by omega, Function.iterate_add_apply, step_6m]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072893_c2.main) := by
  intro ⟨_, _, h3⟩
  have hnot : ¬ InSeq 3 := by
    rintro ⟨_, hev⟩
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hval := hN (6 * N + 2) (by omega)
    rw [c_3_mod6_1] at hval
    omega
  obtain ⟨K, hK | hK | hK⟩ := h3 3 (by omega) hnot
  · have hval := hK (6 * K + 5) (by omega)
    rw [c_3_mod6_4] at hval
    omega
  · have hval := hK (5 * K + 5)
    rw [show K + (5 * K + 5) = 6 * K + 5 by omega, c_3_mod6_4] at hval
    have hmem : (-3 : ℤ) ∈ ([3, 1, 2, -1] : List ℤ) := by rw [hval]; exact List.getElem_mem _
    revert hmem; decide
  · have hval := hK (5 * K + 5)
    rw [show K + (5 * K + 5) = 6 * K + 5 by omega, c_3_mod6_4] at hval
    have hmem : (-3 : ℤ) ∈ ([0, -1, 1, 0, 1, -1] : List ℤ) := by rw [hval]; exact List.getElem_mem _
    revert hmem; decide
