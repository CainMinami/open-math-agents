import OMAStatements.S_mo_472795_c2

open CategoryTheory Limits MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_472795_c2.main := by
  intro R _ V _ _ _ _ _ _ C _ _ _ _ _ _ ha t ht
  have hz {X Y : C} : eHomEquiv V (0 : X ⟶ Y) = 0 := by
    have e := ha (0 : X ⟶ Y) 0
    rw [zero_add] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  let h : MonoidalPreadditive C := {
    whiskerLeft_zero := by
      intro X Y Z
      apply (eHomEquiv V).injective
      rw [← id_tensorHom, ht, hz, hz, MonoidalPreadditive.tensor_zero,
        zero_comp, comp_zero]
    zero_whiskerRight := by
      intro X Y Z
      apply (eHomEquiv V).injective
      rw [← tensorHom_id, ht, hz, hz, MonoidalPreadditive.zero_tensor,
        zero_comp, comp_zero]
    whiskerLeft_add := by
      intro X Y Z f g
      apply (eHomEquiv V).injective
      simp only [← id_tensorHom, ht, ha, MonoidalPreadditive.tensor_add,
        Preadditive.add_comp, Preadditive.comp_add]
    add_whiskerRight := by
      intro X Y Z f g
      apply (eHomEquiv V).injective
      simp only [← tensorHom_id, ht, ha, MonoidalPreadditive.add_tensor,
        Preadditive.add_comp, Preadditive.comp_add] }
  refine ⟨h, HomologicalComplex.monoidalCategory C (ComplexShape.down ℕ), rfl, ?_⟩
  intro A B D E u v
  have step {K L P Q : ChainComplex C ℕ} {f : K ⟶ L} {g : L ⟶ K}
      {a : P ⟶ Q} {b : Q ⟶ P} (s : Homotopy (f ≫ g) (𝟙 K))
      (r : Homotopy (a ≫ b) (𝟙 P)) :
      Homotopy ((f ⊗ₘ a) ≫ (g ⊗ₘ b)) (𝟙 (K ⊗ P)) := by
    rw [tensorHom_comp_tensorHom, ← id_tensorHom_id K P]
    exact (HomologicalComplex.mapBifunctorMapHomotopy₁ s (a ≫ b)
      (curriedTensor C) (ComplexShape.down ℕ)).trans
        (HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) r
          (curriedTensor C) (ComplexShape.down ℕ))
  exact ⟨⟨u.hom ⊗ₘ v.hom, u.inv ⊗ₘ v.inv,
    step u.homotopyHomInvId v.homotopyHomInvId,
    step u.homotopyInvHomId v.homotopyInvHomId⟩⟩
