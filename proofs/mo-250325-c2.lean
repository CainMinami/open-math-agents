import OMAStatements.S_mo_250325_c2

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_250325_c2

theorem OMA.solution : type_of% @OMA.S_mo_250325_c2.main := by
  constructor
  · let cat : SmallCategory Bool := {
      Hom := fun _ _ => Unit
      id := fun _ => ()
      comp := fun _ _ => () }
    let fp : HasFiniteProducts Bool := ⟨fun n => ⟨fun F => by
      let c : Cone F := { pt := false, π := { app := fun _ => () } }
      exact ⟨⟨c, { lift := fun _ => () }⟩⟩⟩⟩
    let P := fun x y : Bool => !(x && y)
    refine ⟨Bool, inferInstance, inferInstance, P, fun _ _ => (), fun _ _ => (), ?_, ?_, ?_⟩
    · intro X Y
      exact ⟨{ lift := fun _ => () }⟩
    · rintro ⟨M, _, h⟩
      let d := @Discrete.mk Bool
      have e := Discrete.eq_of_hom
        (MonoidalCategory.associator (d false) (d false) (d true)).hom
      dsimp [d] at e
      rw [h, h, h, h] at e
      contradiction
    · rintro ⟨h⟩
      let A : Boolᵒᵖ ⥤ Type := (Functor.const Boolᵒᵖ).obj Unit
      let s (t : Bool) : A ⟶ G A :=
        { app := fun _ => ↾fun _ => ⟨t, (), ()⟩
          naturality := by intros; rfl }
      have e := congrArg (fun f : A ⟶ G A => (f.app (op false) ()).1)
        (h.hom_ext (s false) (s true))
      exact Bool.false_ne_true e
  · intro E _ _ X A B a ha
    refine ⟨fun U x z =>
      ⟨X ⨯ z.1, a (X ⨯ z.1) prod.fst (A.map prod.snd.op z.2.1),
        prod.lift x z.2.2⟩, ?_, ?_, ?_⟩
    · rintro U V f x ⟨T, t, g⟩
      exact congrArg (fun k : V ⟶ X ⨯ T =>
        (⟨X ⨯ T, a (X ⨯ T) prod.fst (A.map prod.snd.op t), k⟩ : (G B).obj (op V)))
        (prod.comp_lift f x g)
    · intros
      rfl
    · rintro U x ⟨T, t, g⟩
      change B.map (prod.lift x g).op
        (a (X ⨯ T) prod.fst (A.map prod.snd.op t)) = a U x (A.map g.op t)
      rw [ha, prod.lift_fst, ← Functor.map_comp_apply, ← op_comp, prod.lift_snd]
