import OMAStatements.S_oeis_a328138_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328138_c2.main) := by
  intro h
  obtain ⟨k, _, hk⟩ := (h 15 (by decide) ⟨7, rfl⟩).nonempty
  have hr : k % 15 ≡ k [MOD 15] := Nat.mod_modEq _ _
  have impossible : ∀ r : Fin 15, ¬ (r.val ^ 15 + r.val ≡ 1 [MOD 15]) := by
    decide
  exact impossible ⟨k % 15, Nat.mod_lt _ (by decide)⟩ (((hr.pow 15).add hr).trans hk)
