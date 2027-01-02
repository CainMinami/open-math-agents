import OMAStatements.S_mo_408116_c2

private def factorEquiv {S : Type} (f : S → S) :
    {p : (S → S) × (S → S) // p.1 ∘ p.2 = f} ≃
      Σ g : S → S, ∀ t : S, {x : S // f x = t} → {y : S // g y = t} where
  toFun p := ⟨p.val.1, fun _ x =>
    ⟨p.val.2 x.val, (congrFun p.property x.val).trans x.property⟩⟩
  invFun q := ⟨(q.1, fun x => (q.2 (f x) ⟨x, rfl⟩).val),
    funext fun x => (q.2 (f x) ⟨x, rfl⟩).property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨g, u⟩
    apply congrArg (Sigma.mk g)
    funext t x
    rcases x with ⟨x, rfl⟩
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_408116_c2.main := by
  classical
  intro S _ f
  rw [Nat.card_congr (factorEquiv f)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ]
