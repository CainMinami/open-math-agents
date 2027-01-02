import OMAStatements.S_mo_422166_c2
open CategoryTheory MonoidalCategory OMA.S_mo_422166_c2

theorem OMA.solution : type_of% @OMA.S_mo_422166_c2.main := by
  intro C c m S R
  refine ⟨⟨fun h => Subtype.ext h⟩, ?_⟩
  let _inst : MonoidalCategory (Obj R) := {
    tensorObj := fun X Y => ⟨_, R.mul X.extra Y.extra⟩
    tensorUnit := ⟨_, R.unit⟩
    tensorHom := fun f g => ⟨f.val ⊗ₘ g.val, R.tensor f.property g.property⟩
    whiskerLeft := fun X _ _ f => ⟨X.base ◁ f.val, by
      rw [← id_tensorHom]
      exact R.tensor (R.ident X.extra) f.property⟩
    whiskerRight := fun f Y => ⟨f.val ▷ Y.base, by
      rw [← tensorHom_id]
      exact R.tensor f.property (R.ident Y.extra)⟩
    associator := fun X Y Z => {
      hom := ⟨_, (R.assoc X.extra Y.extra Z.extra).1⟩
      inv := ⟨_, (R.assoc X.extra Y.extra Z.extra).2⟩
      hom_inv_id := Subtype.ext (α_ X.base Y.base Z.base).hom_inv_id
      inv_hom_id := Subtype.ext (α_ X.base Y.base Z.base).inv_hom_id }
    leftUnitor := fun X => {
      hom := ⟨_, (R.left X.extra).1⟩
      inv := ⟨_, (R.left X.extra).2⟩
      hom_inv_id := Subtype.ext (λ_ X.base).hom_inv_id
      inv_hom_id := Subtype.ext (λ_ X.base).inv_hom_id }
    rightUnitor := fun X => {
      hom := ⟨_, (R.right X.extra).1⟩
      inv := ⟨_, (R.right X.extra).2⟩
      hom_inv_id := Subtype.ext (ρ_ X.base).hom_inv_id
      inv_hom_id := Subtype.ext (ρ_ X.base).inv_hom_id }
    tensorHom_def := fun f g => Subtype.ext (tensorHom_def f.val g.val)
    id_tensorHom_id := fun X Y => Subtype.ext (id_tensorHom_id X.base Y.base)
    tensorHom_comp_tensorHom := fun f g h k =>
      Subtype.ext (tensorHom_comp_tensorHom f.val g.val h.val k.val)
    whiskerLeft_id := fun X Y => Subtype.ext (whiskerLeft_id X.base Y.base)
    id_whiskerRight := fun X Y => Subtype.ext (id_whiskerRight X.base Y.base)
    associator_naturality := fun f g h => Subtype.ext (associator_naturality f.val g.val h.val)
    leftUnitor_naturality := fun f => Subtype.ext (leftUnitor_naturality f.val)
    rightUnitor_naturality := fun f => Subtype.ext (rightUnitor_naturality f.val)
    pentagon := fun W X Y Z => Subtype.ext (pentagon W.base X.base Y.base Z.base)
    triangle := fun X Y => Subtype.ext (triangle X.base Y.base) }
  refine ⟨inferInstance, rfl, fun _ _ => rfl, ⟨Functor.CoreMonoidal.toMonoidal ?_⟩⟩
  refine { εIso := Iso.refl _, μIso := fun _ _ => Iso.refl _
           μIso_hom_natural_left := by
             intro X Y f Z
             change (f.val ▷ Z.base) ≫ 𝟙 _ = 𝟙 _ ≫ (f.val ▷ Z.base)
             simp
           μIso_hom_natural_right := by
             intro X Y Z f
             change (Z.base ◁ f.val) ≫ 𝟙 _ = 𝟙 _ ≫ (Z.base ◁ f.val)
             simp
           associativity := by
             intro X Y Z
             change (𝟙 (X.base ⊗ Y.base) ▷ Z.base) ≫ 𝟙 _ ≫ (α_ X.base Y.base Z.base).hom =
               (α_ X.base Y.base Z.base).hom ≫ (X.base ◁ 𝟙 (Y.base ⊗ Z.base)) ≫ 𝟙 _
             simp
           left_unitality := by
             intro X
             change (λ_ X.base).hom = (𝟙 (𝟙_ C) ▷ X.base) ≫ 𝟙 _ ≫ (λ_ X.base).hom
             simp
           right_unitality := by
             intro X
             change (ρ_ X.base).hom = (X.base ◁ 𝟙 (𝟙_ C)) ≫ 𝟙 _ ≫ (ρ_ X.base).hom
             simp }
