import OMAStatements.S_mo_495763_c2

open CategoryTheory OMA.S_mo_495763_c2

namespace FatComparison

def domain (n : SimplexCategory) : slice n ⥤ SimplexCategory where
  obj X := X.left.arrow.left
  map f := f.left.sq.left
  map_id _ := rfl
  map_comp _ _ := rfl

def encode (n : SimplexCategory) : nerve (slice n) ⟶ liftedSimplex n where
  app k := ↾fun x ↦
    { base := (nerveMap (project n)).app k x
      top := x ⋙ domain n
      quotientMap :=
        { app := fun i => (x.obj i).left.arrow.hom
          naturality := fun _ _ f => Arrow.w (x.map f).left.sq }
      mono := fun f => (x.map f).left.mono
      epi := fun i => (x.obj i).left.epi }
  naturality _ _ _ := rfl

private theorem square_ext {X Y : Fat} {f g : Square X Y} (h : f.sq = g.sq) : f = g := by
  cases f
  cases g
  simp_all

def decodeChain {n : SimplexCategory} {k : SimplexCategoryᵒᵖ} (x : Lifted n k) :
    Fin (k.unop.len + 1) ⥤ slice n where
  obj i := ⟨⟨Arrow.mk (x.quotientMap.app i), x.epi i⟩, ⟨⟨⟩⟩, (x.base.obj i).hom⟩
  map f := CostructuredArrow.homMk
    ⟨Arrow.homMk (x.top.map f) (x.base.map f).left (x.quotientMap.naturality f),
      x.mono f⟩ (Over.w (x.base.map f))
  map_id i := by
    apply CostructuredArrow.hom_ext
    apply square_ext
    apply Arrow.hom_ext
    · exact x.top.map_id i
    · exact congrArg (fun f => Over.Hom.left f) (x.base.map_id i)
  map_comp f g := by
    apply CostructuredArrow.hom_ext
    apply square_ext
    apply Arrow.hom_ext
    · exact x.top.map_comp f g
    · exact congrArg (fun h => Over.Hom.left h) (x.base.map_comp f g)

def decode (n : SimplexCategory) : liftedSimplex n ⟶ nerve (slice n) where
  app _ := ↾fun x ↦ decodeChain x
  naturality _ _ _ := rfl

def comparison (n : SimplexCategory) : nerve (slice n) ≅ liftedSimplex n where
  hom := encode n
  inv := decode n
  hom_inv_id := rfl
  inv_hom_id := by rfl

end FatComparison

theorem OMA.solution : type_of% @OMA.S_mo_495763_c2.main :=
  ⟨FatComparison.comparison, fun _ => rfl, fun _ => by rfl⟩
