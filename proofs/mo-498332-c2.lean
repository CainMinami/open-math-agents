import OMAStatements.S_mo_498332_c2

open CategoryTheory OMA.S_mo_498332_c2

private def twistIso {A B : Type} [Category.{0} A] [Category.{0} B]
    (F : A ⥤ B) (a : ∀ X, F.obj X ≅ F.obj X) : F ≅ twist F a :=
  NatIso.ofComponents a (by intros; simp [twist])

private theorem classify {A B : Type} [Category.{0} A] [Category.{0} B]
    (h : Skeletal B) (F G : A ⥤ B) (i : F ≅ G) : ∃ a, G = twist F a := by
  have ho : G.obj = F.obj := funext fun X => h ⟨(i.app X).symm⟩
  cases G with
  | mk obj m mid mcomp =>
    change obj = F.obj at ho
    subst obj
    refine ⟨fun X => i.app X, ?_⟩
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro X Y f
    change m f = eqToHom (rfl : F.obj X = F.obj X) ≫ (i.inv.app X ≫ F.map f ≫ i.hom.app Y) ≫ eqToHom (rfl : F.obj Y = F.obj Y)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [i.hom.naturality f]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_498332_c2.main := by
  intro C D _ _ hC hD L
  constructor
  · constructor
    · intro h
      obtain ⟨R, ⟨adj⟩⟩ := h.exists_rightAdjoint
      refine ⟨R.obj, ⟨adj.homEquiv, fun _ _ _ f g => adj.homEquiv_naturality_left f g⟩, ?_⟩
      rintro r ⟨e, he⟩
      have adj' := Adjunction.adjunctionOfEquivRight (F := L) (G_obj := r) e he
      exact funext fun Y => hC ⟨(adj'.rightAdjointUniq adj).app Y⟩
    · rintro ⟨r, ⟨e, he⟩, _⟩
      exact (Adjunction.adjunctionOfEquivRight (F := L) (G_obj := r) e he).isLeftAdjoint
  · intro R adj
    constructor
    · intro S
      constructor
      · rintro ⟨b⟩
        exact classify hC R S (adj.rightAdjointUniq b)
      · rintro ⟨a, rfl⟩
        exact ⟨adj.ofNatIsoRight (twistIso R a)⟩
    · intro K
      constructor
      · rintro ⟨b⟩
        exact classify hD L K (adj.leftAdjointUniq b)
      · rintro ⟨a, rfl⟩
        exact ⟨adj.ofNatIsoLeft (twistIso L a)⟩
