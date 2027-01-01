import OMAStatements.S_mo_134642_c2

open CategoryTheory Opposite OMA.S_mo_134642_c2

private def flipBool : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro b; cases b <;> rfl

private theorem obstruction (a : ℤ → Arrow (Discrete Bool ⥤ Discrete Bool))
    (ha : ∀ i x, ((a i).left.obj x).as = !x.as)
    (l r : ℕ) (D : (ℕ × ℕ)ᵒᵖ ⥤ Arrow (Discrete Bool ⥤ Discrete Bool))
    (h : ∀ p : ℕ × ℕ, Nonempty (D.obj (op p) ≅ window a (l+p.1) (r+p.2))) :
    False := by
  obtain ⟨u⟩ := h (0, 1)
  obtain ⟨v⟩ := h (0, 0)
  let step : ((0,0) : ℕ × ℕ) ⟶ ((0,1) : ℕ × ℕ) := ⟨𝟙 (0 : ℕ), homOfLE (Nat.zero_le 1)⟩
  let t := u.inv ≫ D.map step.op ≫ v.hom
  have bad := Discrete.eq_of_hom (t.left.app ⟨false⟩)
  let x := (window a l r).left.obj ⟨false⟩
  change ((a (-(l : ℤ) + ↑(l+r) + 1)).left.obj x).as = x.as at bad
  rw [ha] at bad
  cases hx : x.as <;> rw [hx] at bad <;> contradiction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134642_c2.main) := by
  intro H
  let E := Discrete.equivalence flipBool
  let F := fun _ : ℤ => E.functor
  have f : ∀ i, F i ⊣ F (i+1) := fun _ => E.toAdjunction
  obtain ⟨e, o, _, _, _, l, r, D, h, _⟩ := H F F f f (𝟙 _)
  refine obstruction _ ?_ l r D h
  intro i x
  split <;> rfl
