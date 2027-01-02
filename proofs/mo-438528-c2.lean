import OMAStatements.S_mo_438528_c2

open CategoryTheory OMA.S_mo_438528_c2

theorem OMA.solution : type_of% @OMA.S_mo_438528_c2.main := by
  intro A B instA instB e
  have factor (m : Mixed e) (X : A) (Y Z : B) (f : X ⟶ e Y) (g : Y ⟶ Z) :
      m.val X Y Z f g = f ≫ m.val (e Y) Y Z (𝟙 (e Y)) g := by
    rw [← m.property.2.1, Category.comp_id]
  let extract : Mixed e → FixedFunctor e := fun m =>
    ⟨fun Y Z g => m.val (e Y) Y Z (𝟙 (e Y)) g, fun Y => m.property.1 _ _ _, by
      intro Y Z T g h
      dsimp only
      rw [← m.property.2.2, ← factor]⟩
  let act : FixedFunctor e → Mixed e := fun F =>
    ⟨fun _ Y Z f g => f ≫ F.val Y Z g, by
      intro X Y f
      dsimp only
      rw [F.property.1, Category.comp_id], by
      intro W X Y Z k f g
      exact Category.assoc _ _ _, by
      intro X Y Z T f g h
      dsimp only
      rw [F.property.2, Category.assoc]⟩
  refine ⟨⟨extract, act, ?_, ?_⟩, factor⟩
  · intro m
    apply Subtype.ext
    funext X Y Z f g
    exact (factor m X Y Z f g).symm
  · intro F
    apply Subtype.ext
    funext Y Z g
    exact Category.id_comp (F.val Y Z g)
