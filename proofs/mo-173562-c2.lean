import OMAStatements.S_mo_173562_c2

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Presheaf

namespace Witness
variable {T : TopCat.{0}} {A X : TopCat.Sheaf (Type 0) T}
  (f : A ⟶ X) {U : Opens T} (x : X.obj.obj (op U))

structure Lift where
  dom : Opens T
  le : dom ≤ U
  val : A.obj.obj (op dom)
  projects : f.hom.app (op dom) val = X.obj.map (homOfLE le).op x

variable {f x}

def Extends (a b : Lift f x) : Prop :=
  ∃ h : a.dom ≤ b.dom, A.obj.map (homOfLE h).op b.val = a.val

lemma trans {a b c : Lift f x} (hab : Extends a b) (hbc : Extends b c) :
    Extends a c := by
  obtain ⟨h, e⟩ := hab
  obtain ⟨k, d⟩ := hbc
  refine ⟨h.trans k, ?_⟩
  rw [← e, ← d, ← Functor.map_comp_apply]
  rfl

lemma glue {I : Type} (a : I → Lift f x)
    (hc : IsCompatible A.obj (fun i => (a i).dom) (fun i => (a i).val)) :
    ∃ b : Lift f x, ∀ i, Extends (a i) b := by
  let D := fun i => (a i).dom
  obtain ⟨t, ht, _⟩ := A.existsUnique_gluing D (fun i => (a i).val) hc
  exact ⟨⟨iSup D, iSup_le (fun i => (a i).le), t,
    TopCat.Sheaf.eq_app_of_locally_eq (f := f) (t := x) ht
      (fun i => (a i).le) (fun i => (a i).projects)⟩,
    fun i => ⟨le_iSup D i, ht i⟩⟩

lemma maximalLift (f : A ⟶ X) (x : X.obj.obj (op U)) :
    ∃ a : Lift f x, ∀ b, Extends a b → Extends b a := by
  refine exists_maximal_of_chains_bounded ?_ trans
  intro c hc
  suffices h : IsCompatible A.obj (fun i : c => i.val.dom) (fun i => i.val.val) by
    obtain ⟨b, hb⟩ := glue (fun i : c => i.val) h
    exact ⟨b, fun i hi => hb ⟨i, hi⟩⟩
  intro i j
  by_cases e : i.val = j.val
  · have : i = j := Subtype.ext e
    subst j
    rfl
  rcases hc i.property j.property e with ⟨h, d⟩ | ⟨h, d⟩
  all_goals
    dsimp only
    rw [← d, ← Functor.map_comp_apply]
    rfl

lemma merge (a b : Lift f x)
    (h : A.obj.map (Opens.infLELeft a.dom b.dom).op a.val =
      A.obj.map (Opens.infLERight a.dom b.dom).op b.val) :
    ∃ c, Extends a c ∧ Extends b c := by
  let d : Bool → Lift f x := fun i => if i then a else b
  have hc : IsCompatible A.obj (fun i => (d i).dom) (fun i => (d i).val) := by
    intro i j
    cases i <;> cases j
    · rfl
    · have e := congrArg (fun t => A.obj.map
        (homOfLE (le_of_eq (inf_comm b.dom a.dom))).op t) h.symm
      dsimp only at e
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply] at e
      exact e
    · exact h
    · rfl
  obtain ⟨c, h'⟩ := glue d hc
  exact ⟨c, h' true, h' false⟩

end Witness

theorem OMA.solution : type_of% @OMA.S_mo_173562_c2.main := by
  intro T A X Y φ _ f he
  apply isSheaf_of_isSheafUniqueGluing_types
  intro I D sf hc
  let s : ∀ i, X.obj.obj (op (D i)) := fun i => (sf i).val
  have hs : IsCompatible X.obj D s := fun i j => congrArg Subtype.val (hc i j)
  obtain ⟨x, hx, ux⟩ := X.existsUnique_gluing D s hs
  obtain ⟨a, ha⟩ := Witness.maximalLift f x
  have full : iSup D ≤ a.dom := by
    apply iSup_le
    intro i p hp
    obtain ⟨u, hu⟩ : ∃ u, f.hom.app (op (D i)) u = s i := (sf i).property
    have eu := hu.trans (hx i).symm
    obtain ⟨W, hw, pw, extW⟩ := he (D i) u p hp
    let L := a.dom ⊓ W
    have k : L ≤ W := inf_le_right
    have l : L ≤ a.dom := inf_le_left
    obtain ⟨v, hv, ev⟩ := extW L k (A.obj.map (homOfLE l).op a.val) (by
      rw [NatTrans.naturality_apply, a.projects, eu, ← Functor.map_comp_apply,
        ← Functor.map_comp_apply]
      rfl)
    have wle := hw.trans (le_iSup D i)
    have proj : f.hom.app (op W) v = X.obj.map (homOfLE wle).op x := by
      rw [hv, eu, ← Functor.map_comp_apply]
      rfl
    let b : Witness.Lift f x := ⟨W, wle, v, proj⟩
    obtain ⟨c, ac, bc⟩ := Witness.merge a b ev.symm
    exact (Witness.trans bc (ha c ac)).choose pw
  have inRange : ∃ t, f.hom.app (op (iSup D)) t = x := by
    refine ⟨A.obj.map (homOfLE full).op a.val, ?_⟩
    rw [NatTrans.naturality_apply, a.projects, ← Functor.map_comp_apply]
    change X.obj.map (𝟙 (op (iSup D))) x = x
    exact ConcreteCategory.congr_hom (X.obj.map_id _) x
  refine ⟨⟨x, inRange⟩, fun i => Subtype.ext (hx i), ?_⟩
  intro y hy
  exact Subtype.ext (ux y.val (fun i => congrArg Subtype.val (hy i)))
