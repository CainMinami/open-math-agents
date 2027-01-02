import OMAStatements.S_mo_282403_c2

open CategoryTheory Opposite OMA.S_mo_282403_c2

namespace SpanProof

variable {C : Type} [SmallCategory C] {F : Cᵒᵖ ⥤ C ⥤ Type}
  {T : Type} [SmallCategory T]

def lift (P : SpanCocone F T) : El F ⥤ T where
  obj A := P.leg A.base A.val
  map {A B} f := P.cell f.val A.val B.val f.property
  map_id A := P.unit A.base A.val (by simp [Match])
  map_comp {A B E} f g := P.comp f.val g.val A.val B.val E.val
    f.property g.property (f ≫ g).property

def liftNat (H K : El F ⥤ T)
    (m : Modification F T (restrict F T H) (restrict F T K)) : H ⟶ K where
  app A := m.app A.base A.val
  naturality {A B} f := m.comm f.val A.val B.val f.property

end SpanProof

theorem OMA.solution : type_of% @OMA.S_mo_282403_c2.main := by
  constructor
  · intro J inst G A cat
    constructor
    · exact (show (El G ⥤ A) ≃ SpanCocone G A from
        ⟨restrict G A, SpanProof.lift, fun _ => rfl, fun _ => rfl⟩).bijective
    · intro H K
      exact (show (H ⟶ K) ≃ Modification G A (restrict G A H) (restrict G A K) from
        ⟨restrictNat G A H K, SpanProof.liftNat H K, fun _ => rfl, fun _ => rfl⟩).bijective
  · refine ⟨coyoneda, fun X _ => X, ?_, ?_⟩
    · intro X Y f a
      exact le_antisymm (leOfHom f) (leOfHom (show Y ⟶ X from a))
    · rintro ⟨H, h⟩
      let i : El (coyoneda (C := Bool)) := ⟨false, 𝟙 false⟩
      let j : El (coyoneda (C := Bool)) := ⟨true, 𝟙 true⟩
      let f : i ⟶ j := ⟨homOfLE (show false ≤ true by decide), by
        unfold Match
        change (_ : false ⟶ true) = _
        exact Subsingleton.elim _ _⟩
      have arrow : H.obj i ⟶ H.obj j := H.map f
      rw [show H.obj i = Discrete.mk false from h false _,
          show H.obj j = Discrete.mk true from h true _] at arrow
      have e : false = true := Discrete.eq_of_hom arrow
      cases e
