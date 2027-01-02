import OMAStatements.S_mo_105657_c2

private abbrev Words (q n : ℕ) := Fin n → Fin (q+2)

private theorem countWords (q n : ℕ) : Nat.card (Words q n) = (q+2)^n := by
  simp [Words, Nat.card_eq_fintype_card]

theorem OMA.solution : type_of% @OMA.S_mo_105657_c2.main := by
  refine ⟨Words, fun _ _ => inferInstance, fun _ _ x i => x i = 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro q n
    rw [countWords, countWords, pow_succ]
    have hp : 0 < (q+2)^n := by positivity
    nlinarith
  · intro q
    simp only [countWords, pow_one]
    omega
  · intro q n s
    let e : ↥(sᶜ : Finset (Fin n)) ≃ Fin (n-s.card) :=
      Fintype.equivFinOfCardEq (by simp)
    refine ⟨Equiv.trans (β := ↥(sᶜ : Finset (Fin n)) → Fin (q+1+2))
      ?_ (Equiv.arrowCongr e (Equiv.refl _))⟩
    exact {
      toFun := fun x i => x.val i.val
      invFun := fun f => ⟨fun i => if h : i ∈ s then 0 else f ⟨i, Finset.mem_compl.mpr h⟩,
        fun i hi => dif_pos hi⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        by_cases h : i ∈ s
        · exact (dif_pos h).trans (x.property i h).symm
        · exact dif_neg h
      right_inv := by
        intro f
        funext i
        exact dif_neg (Finset.mem_compl.mp i.property) }
  · intro q n
    exact ⟨{
      toFun := fun x i => Fin.pred (x.val i) (x.property i)
      invFun := fun f => ⟨fun i => (f i).succ, fun i => Fin.succ_ne_zero _⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        exact Fin.succ_pred (x.val i) (x.property i)
      right_inv := by
        intro f
        funext i
        exact Fin.pred_succ _ }⟩
  · intro q n
    simp only [countWords, Nat.cast_pow]
    have h : ((q+2 : ℕ) : ℤ) = ((q+1+2 : ℕ) : ℤ) + (-1) := by omega
    rw [h, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    ring
