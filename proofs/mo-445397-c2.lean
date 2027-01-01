import OMAStatements.S_mo_445397_c2
import Mathlib

open CategoryTheory CategoryTheory.MonoidalCategory

namespace Mo445397Aux

open OMA.S_mo_445397_c2

/-- A natural transformation out of a constant functor is determined by any one component
together with the structure maps of the target. -/
theorem app_eq {J : Type} [SmallCategory J] {M : Type 1} [Category.{0} M]
    (X : M) (Y : J ⥤ M) (φ : (Functor.const J).obj X ⟶ Y) {z j : J} (u : z ⟶ j) :
    φ.app j = φ.app z ≫ Y.map u := by
  simpa using φ.naturality u

/-- The transformation out of a constant functor with given component at an initial object. -/
noncomputable def ext {J : Type} [SmallCategory J] {M : Type 1} [Category.{0} M] {z : J}
    (hz : IsInitialObj z) (X : M) (Y : J ⥤ M) (f : X ⟶ Y.obj z) : (Functor.const J).obj X ⟶ Y where
  app j := f ≫ Y.map (hz.1 j).some
  naturality j k g := by
    have hu : (hz.1 j).some ≫ g = (hz.1 k).some := hz.2 k _ _
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      Category.assoc, ← Functor.map_comp, hu]

/-- The adjunction `const ⊣ ev_z`. -/
noncomputable def adj {J : Type} [SmallCategory J] {M : Type 1} [Category.{0} M] {z : J}
    (hz : IsInitialObj z) : Functor.const J ⊣ (evaluation J M).obj z :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun φ => φ.app z
          invFun := fun f => ext hz X Y f
          left_inv := fun φ => by
            ext j
            exact (app_eq X Y φ (hz.1 j).some).symm
          right_inv := fun f => by
            have hzz : (hz.1 z).some = 𝟙 z := hz.2 z _ _
            change f ≫ Y.map (hz.1 z).some = f
            rw [hzz, Y.map_id]
            exact Category.comp_id f }
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        ext j
        change (f ≫ g) ≫ Y.map _ = f ≫ g ≫ Y.map _
        rw [Category.assoc]
      homEquiv_naturality_right := fun {X Y Y'} f g => rfl }

/-- If `const ⊣ ev_z` on `Type`-valued functors, then `z` is initial: compare with `Hom(z, -)`. -/
theorem initial_of_adj {J : Type} [SmallCategory J] (z : J)
    (a : (Functor.const J : Type ⥤ J ⥤ Type) ⊣ (evaluation J Type).obj z) : IsInitialObj z := by
  have key : ∃ φ : (Functor.const J).obj PUnit ⟶ coyoneda.obj (Opposite.op z),
      φ.app z PUnit.unit = 𝟙 z := by
    refine ⟨(a.homEquiv PUnit (coyoneda.obj (Opposite.op z))).symm (TypeCat.ofHom fun _ => 𝟙 z), ?_⟩
    have h := (a.homEquiv PUnit (coyoneda.obj (Opposite.op z))).apply_symm_apply (TypeCat.ofHom fun _ => 𝟙 z)
    rw [Adjunction.homEquiv_unit] at h
    exact types_congr_hom h PUnit.unit
  obtain ⟨φ, hφ⟩ := key
  have huniq : ∀ (j : J) (f : z ⟶ j), f = φ.app j PUnit.unit := by
    intro j f
    have h := types_congr_hom (φ.naturality f) PUnit.unit
    have h' : φ.app j PUnit.unit = φ.app z PUnit.unit ≫ f := h
    rw [h', hφ, Category.id_comp]
  exact ⟨fun j => ⟨φ.app j PUnit.unit⟩, fun j f g => (huniq j f).trans (huniq j g).symm⟩

theorem simplex (n : ℕ) : IsInitialObj (Opposite.op (SimplexCategory.mk n)) ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have h1 := h.2 (Opposite.op (SimplexCategory.mk 0))
      (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk n) 0).op
      (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk n) (Fin.last n)).op
    have h2 := Quiver.Hom.op_inj h1
    have h3 := congrArg (fun f => (SimplexCategory.Hom.toOrderHom f) 0) h2
    have h4 : (0 : Fin (n + 1)) = Fin.last n := h3
    have h5 := congrArg Fin.val h4
    simp at h5
    omega
  · rintro rfl
    exact ⟨fun j => ⟨(SimplexCategory.isTerminalZero.from j.unop).op⟩,
      fun j f g => Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

end Mo445397Aux

open Mo445397Aux OMA.S_mo_445397_c2

theorem OMA.solution : type_of% @OMA.S_mo_445397_c2.main := by
  refine ⟨?_, fun J _ z ⟨a⟩ => initial_of_adj z a, simplex⟩
  intro J _ M _ _ z hz
  have hsym : ∀ (X : M) (Y : J ⥤ M) (φ : (Functor.const J).obj X ⟶ Y),
      (adj hz).homEquiv X Y φ = φ.app z := by
    intro X Y φ
    simp [adj]
  refine ⟨⟨adj hz, hsym, ?_⟩, ?_, ?_⟩
  · intro X Y f j u
    have h := hsym X Y (((adj hz).homEquiv X Y).symm f)
    rw [Equiv.apply_symm_apply] at h
    rw [app_eq X Y _ u, ← h]
  · intro X X' j k g
    show ((Functor.const J).obj X).map g ⊗ₘ ((Functor.const J).obj X').map g = 𝟙 (X ⊗ X')
    simp
  · intro X X' Y Y' φ φ'
    rfl
