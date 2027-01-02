import OMAStatements.S_mo_324656_c2
open CategoryTheory Opposite OMA.S_mo_324656_c2

theorem OMA.solution : type_of% @OMA.S_mo_324656_c2.main := by
  let e : ∀ X A, (glob.obj X ⟶ A) ≃ (X ⟶ spv.obj A) := fun X A =>
    { toFun := fun f => show Map X (spectrum A.unop) from
        ⟨fun x => pull f.unop (X.val x), by
          apply continuous_generateFrom_iff.mpr
          rintro _ ⟨a, b, rfl⟩
          change @IsOpen X.pts X.top {x : X.pts | (X.val x).vle (f.unop a) (f.unop b) ∧
            ¬ (X.val x).vle (f.unop b) (f.unop 0)}
          rw [map_zero]
          exact X.opens _ _, f.unop, fun _ _ _ => Iff.rfl⟩
      invFun := fun g => glob.map g
      left_inv := fun _ => rfl
      right_inv := by
        intro g
        change Map X (spectrum A.unop) at g
        obtain ⟨u, hu, p, hp⟩ := g
        have h : (fun x => pull p (X.val x)) = u := by
          funext x
          apply ValuativeRel.ext
          funext a b
          apply propext
          exact (hp x a b).symm
        cases h
        rfl }
  let d : Adjunction.CoreHomEquiv glob spv :=
    { homEquiv := e
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }
  refine ⟨Adjunction.mkOfHomEquiv d, ?_⟩
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  intros
  rfl
