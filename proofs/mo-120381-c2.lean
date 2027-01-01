import OMAStatements.S_mo_120381_c2

open OMA.S_mo_120381_c2

theorem OMA.solution : type_of% @OMA.S_mo_120381_c2.main := by
  intro N M
  let project : (Σ i : Fin N, Wiring M (i.val + 1)) → Circuits N M :=
    fun w => ⟨w.1, Quot.mk _ w.2⟩
  have hs : Function.Surjective project := by
    rintro ⟨i, q⟩
    induction q using Quot.ind with
    | _ w => exact ⟨⟨i, w⟩, rfl⟩
  refine (Nat.card_le_card_of_surjective project hs).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Wiring, Sym2.card]
