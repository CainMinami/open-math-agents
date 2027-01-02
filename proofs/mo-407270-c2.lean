import OMAStatements.S_mo_407270_c2

section
open OMA.S_mo_407270_c2 DG CategoryTheory
variable {C : DG} {X Y : C.Obj}

theorem exact_cls {f g : C.Edge X Y} : cls f = cls g ↔ Homotopic f g :=
  Equivalence.quot_mk_eq_iff ⟨fun _ => ⟨0, zero_mem _, by simp⟩,
    fun ⟨h, hh, dh⟩ => ⟨-h, neg_mem hh, by simp [dh]⟩,
    fun ⟨h, hh, dh⟩ ⟨k, hk, dk⟩ => ⟨h+k, add_mem hh hk, by simp [dh, dk]⟩⟩ f g

instance : Category C.Obj where
  Hom X Y := C.H Y X
  id X := cls (stationary X)
  comp a b := Quot.lift₂ (fun f g => cls (join f g))
    (fun f _ _ ⟨h, hh, dh⟩ => Quot.sound ⟨C.mul f.1 h, C.graded f.2.1 hh,
      by simp [C.leibniz _ f.2.1, dh, f.2.2, join]⟩)
    (fun _ _ g ⟨h, hh, dh⟩ => Quot.sound ⟨C.mul h g.1, C.graded hh g.2.1,
      by simp [C.leibniz _ hh, dh, g.2.2, join]⟩) b a
  id_comp := Quot.ind fun _ => congrArg cls (Subtype.ext (C.right _))
  comp_id := Quot.ind fun _ => congrArg cls (Subtype.ext (C.left _))
  assoc a b c := Quot.induction_on₃ c b a fun _ _ _ => congrArg cls (Subtype.ext (C.assoc _ _ _).symm)

theorem iso_iff (a : X ⟶ Y) : IsIso a ↔ ∃ f, EquivalenceEdge f ∧ cls f = a :=
  ⟨fun ⟨b, h, k⟩ => by
    rcases a with ⟨f⟩
    rcases b with ⟨g⟩
    exact ⟨f, ⟨g, exact_cls.1 k, exact_cls.1 h⟩, rfl⟩,
  fun ⟨_, ⟨g, h, k⟩, e⟩ => e ▸ ⟨cls g, exact_cls.2 k, exact_cls.2 h⟩⟩

noncomputable def toAut (X : C.Obj) : C.Loop X ≃ Aut X where
  toFun a := @asIso _ _ X X a.1 ((iso_iff _).2 a.2)
  invFun α := ⟨α.hom, (iso_iff _).1 α.isIso_hom⟩
  left_inv _ := rfl
  right_inv _ := Iso.ext rfl

theorem OMA.solution : type_of% @OMA.S_mo_407270_c2.main := by
  intro C
  let G X := (toAut (C := C) X).group
  refine ⟨fun _ _ => exact_cls, G, fun _ _ _ _ _ _ _ => Subtype.ext_iff.trans exact_cls, fun u hu => ?_⟩
  let α := @asIso _ _ _ _ (cls u) ((iso_iff _).2 ⟨u, hu, rfl⟩)
  refine ⟨(toAut _).mulEquiv.trans (α.conjAut.symm.trans (toAut _).mulEquiv.symm), fun f g _ _ => ?_⟩
  refine (toAut _).symm_apply_eq.trans <| (MulEquiv.symm_apply_eq _).trans <| Iso.ext_iff.trans ?_
  rw [Iso.conjAut_hom, Iso.conj_apply, α.eq_inv_comp]
  exact exact_cls

end
