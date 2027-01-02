import OMAStatements.S_mo_107273_c2

open CategoryTheory AlgebraicGeometry OMA.S_mo_107273_c2

private theorem dim_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    componentDim (f ≫ g) x = componentDim g (f x) + componentDim f x := by
  let := (g.residueFieldMap (f x)).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  let _ : Algebra (Z.residueField (g (f x))) (X.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  let _ : IsScalarTower (Z.residueField (g (f x))) (Y.residueField (f x))
      (X.residueField x) := IsScalarTower.of_algebraMap_eq fun a => by
        exact congrArg (fun h : Z.residueField (g (f x)) ⟶ X.residueField x => h.hom a)
          (Scheme.residueFieldMap_comp f g x)
  exact (trdeg_add_eq (Z.residueField (g (f x))) (Y.residueField (f x))
    (A := X.residueField x)).symm

theorem OMA.solution : type_of% @OMA.S_mo_107273_c2.main := by
  intro k _ X Y pX pY _ _ _ _ f hf _ _ n _ hFibers C D hC _ hImage x y hx hy
  have maximal : ∀ z : X, z ⤳ x → z = x := by
    intro z hz
    have sub : C ⊆ closure ({z} : Set X) :=
      (hx.mem_closed_set_iff isClosed_closure).mp (specializes_iff_mem_closure.mp hz)
    exact (hz.antisymm (hx.specializes (hC.2 isIrreducible_singleton.closure sub
      (subset_closure (Set.mem_singleton z))))).eq
  obtain ⟨z, hz, he⟩ := Flat.generalizingMap f
    (hy.specializes (hImage (Set.mem_image_of_mem f hx.mem)))
  have hxy : f x = y := (congrArg f (maximal z hz)).symm.trans he
  rw [← hf, dim_comp, hFibers x (fun w hw _ => maximal w hw), hxy]
