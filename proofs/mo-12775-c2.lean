import OMAStatements.S_mo_12775_c2

open OMA.S_mo_12775_c2

theorem OMA.solution : type_of% @OMA.S_mo_12775_c2.main := by
  constructor
  · intro n R inst A B C
    rfl
  · intro n A B C i j k
    unfold bm
    rw [Ne, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    push Not
    simp [indicator]
    apply exists_congr
    intro l
    exact ⟨fun h => ⟨h.2.2, h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, h.1⟩⟩
