import OMAStatements.S_mo_406503_c2

open CategoryTheory OMA.S_mo_406503_c2
noncomputable section

private def upgrade : Bicategory.{0,0} Space where
  toCategoryStruct := wires
  homCategory := changes
  whiskerLeft := @left
  whiskerRight := @right
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by
    intro _ _ _ _ a
    apply Subtype.ext
    change a.val = 1 * (a.val * 1)
    simp
  comp_whiskerLeft := by
    intro _ _ _ _ _ _ _ _ a
    apply Subtype.ext
    change a.val = 1 * (a.val * 1)
    simp
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by
    intro _ _ _ _ a
    apply Subtype.ext
    change a.val = 1 * (a.val * 1)
    simp
  whiskerRight_comp := by
    intro _ _ _ _ _ _ a _ _
    apply Subtype.ext
    change a.val = 1 * (a.val * 1)
    simp
  whisker_assoc := by
    intro _ _ _ _ _ _ _ a _
    apply Subtype.ext
    change a.val = 1 * (a.val * 1)
    simp
  whisker_exchange := by intros; apply Subtype.ext; exact mul_comm _ _
  pentagon := by
    intros
    apply Subtype.ext
    change (1 : ℂ) * (1 * 1) = 1 * 1
    simp
  triangle := by intros; apply Subtype.ext; exact one_mul _

private theorem sound {X Y : Space} {f g : X ⟶ Y} {z : ℂ} (s : Surface f g z) :
    ∃ a : Cell f g, a.val = z := by
  induction s with
  | tile f z => exact ⟨⟨z, rfl⟩, rfl⟩
  | @stack X Y f g h z w _ _ ih ik =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ik
    exact ⟨(show f ⟶ h from (show f ⟶ g from a) ≫ (show g ⟶ h from b)), rfl⟩
  | @serial X Y Z f g h i z w _ _ ih ik =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ik
    exact ⟨right a h ≫ left g b, rfl⟩
  | @parallel X Y U V f g h i z w _ _ ih ik =>
    obtain ⟨⟨a, rfl⟩, rfl⟩ := ih
    obtain ⟨⟨b, rfl⟩, rfl⟩ := ik
    refine ⟨⟨a * b, ?_⟩, rfl⟩
    unfold scale par
    rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right, mul_smul]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_406503_c2.main := by
  refine ⟨⟨upgrade, ?_, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, ?_, ?_, ?_, ?_⟩
  · letI : Bicategory Space := upgrade
    exact {
      id_comp := by intros; rfl
      comp_id := by intros; rfl
      assoc := by intros; rfl
      leftUnitor_eqToIso := by intros; rfl
      rightUnitor_eqToIso := by intros; rfl
      associator_eqToIso := by intros; rfl }
  · intro X Y f g z
    constructor
    · rintro ⟨s⟩
      exact sound s
    · rintro ⟨⟨a, rfl⟩, rfl⟩
      exact ⟨Surface.tile f a⟩
  · intro X Y Z U V W f g h i
    exact TensorProduct.map_comp g i f h
  · intro X Y f hf
    refine ⟨-f, ?_, ⟨⟨-1, ?_⟩⟩, ⟨⟨-1, ?_⟩⟩⟩
    · intro e
      apply hf
      have he : (-1 : ℂ) • f = (1 : ℂ) • f := by simpa using e
      exact (smul_eq_zero.mp ((sub_smul (-1 : ℂ) 1 f).trans (sub_eq_zero.mpr he))).resolve_left
        (by norm_num)
    · simp [scale]
    · simp [scale]
  · intro X Y
    refine ⟨⟨⟨0, by simp [scale]⟩, ⟨1, by simp [scale]⟩, ?_⟩⟩
    exact fun e => zero_ne_one (congrArg Subtype.val e : (0 : ℂ) = 1)

end
