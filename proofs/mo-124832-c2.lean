import OMAStatements.S_mo_124832_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor OMA.S_mo_124832_c2

private theorem assemble {A B : Type} [Category.{0} A] [Category.{0} B] (U : B ⥤ A)
    (L R : A → B) (η : ∀ a, a ⟶ U.obj (L a)) (ε : ∀ a, U.obj (R a) ⟶ a)
    (h : Universal U L R η ε) : Assembly U L R := by
  let e := fun a b => Equiv.ofBijective _ (h.1 a b)
  let d := fun a b => Equiv.ofBijective _ (h.2 a b)
  have hl : ∀ a b b' (g : b ⟶ b') (f : L a ⟶ b),
      e a b' (f ≫ g) = e a b f ≫ U.map g := by
    intro a b b' g f
    change η a ≫ U.map (f ≫ g) = (η a ≫ U.map f) ≫ U.map g
    rw [U.map_comp, Category.assoc]
  have hr : ∀ b' b a (f : b' ⟶ b) (g : U.obj b ⟶ a),
      (d a b').symm (U.map f ≫ g) = f ≫ (d a b).symm g := by
    intro b' b a f g
    apply (d a b').injective
    rw [Equiv.apply_symm_apply]
    change U.map f ≫ g = U.map (f ≫ (d a b).symm g) ≫ ε a
    rw [U.map_comp, Category.assoc]
    exact congrArg (U.map f ≫ ·) ((d a b).apply_symm_apply g).symm
  exact ⟨⟨_, rfl, ⟨Adjunction.adjunctionOfEquivLeft (G := U) e hl⟩⟩,
    ⟨_, rfl, ⟨Adjunction.adjunctionOfEquivRight (F := U) (fun b a => (d a b).symm) hr⟩⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_124832_c2.main := by
  refine ⟨fun _ _ _ _ => assemble, ?_⟩
  intro C D E _ _ _ F _ _
  constructor
  · exact ⟨fun H => F.pointwiseLeftKanExtension H, fun H => F.pointwiseRightKanExtension H,
      fun H => F.pointwiseLeftKanExtensionUnit H, fun H => F.pointwiseRightKanExtensionCounit H,
      fun H X => ⟨F.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension H X⟩,
      fun H X => ⟨F.pointwiseRightKanExtensionIsPointwiseRightKanExtension H X⟩⟩
  intro L R η ε h
  have u : Universal ((whiskeringLeft D E C).obj F) L R η ε := by
    constructor
    · intro H G
      have p : (LeftExtension.mk (L H) (η H)).IsPointwiseLeftKanExtension :=
        fun X => (h.1 H X).some
      letI : (L H).IsLeftKanExtension (η H) := p.isLeftKanExtension
      exact ((L H).homEquivOfIsLeftKanExtension (η H) G).bijective
    · intro H G
      have p : (RightExtension.mk (R H) (ε H)).IsPointwiseRightKanExtension :=
        fun X => (h.2 H X).some
      letI : (R H).IsRightKanExtension (ε H) := p.isRightKanExtension
      exact ((R H).homEquivOfIsRightKanExtension (ε H) G).bijective
  exact ⟨u, assemble _ _ _ _ _ u⟩
