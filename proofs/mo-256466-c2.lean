import OMAStatements.S_mo_256466_c2
open CategoryTheory OMA.S_mo_256466_c2

theorem OMA.solution : type_of% @OMA.S_mo_256466_c2.main := by
  constructor
  · intro I A D _ _ _ F h
    let adj := fun i => Adjunction.ofIsLeftAdjoint (F.obj i)
    let G : Iᵒᵖ ⥤ D ⥤ A := {
      obj := fun i => (F.obj i.unop).rightAdjoint
      map := fun {i j} f => conjugateEquiv (adj i.unop) (adj j.unop) (F.map f.unop)
      map_id := by intro i; simp
      map_comp := by intro i j k f g; simp [conjugateEquiv_comp] }
    refine ⟨G, ⟨⟨adj, ?_⟩⟩⟩
    intro i j f
    ext a
    exact (unit_conjugateEquiv (adj j) (adj i) (F.map f) a).symm
  · intro I A _ _ B _ L h
    let adj := fun i => Adjunction.ofIsLeftAdjoint (L i)
    let r := fun x : Total L => (L x.idx).rightAdjoint.obj x.val
    let e := fun (a : A) (x : Total L) => (adj x.idx).homEquiv a x.val
    let ev := fun x : Total L => (e (r x) x).symm (𝟙 (r x))
    let m := fun {x y : Total L} (f : Change L x y) =>
      e (r x) y (f.s.app (r x) ≫ f.T.map (ev x) ≫ f.h)
    have nat (a : A) {x y : Total L} (f : Change L x y)
        (v : (L x.idx).obj a ⟶ x.val) :
        e a y (f.s.app a ≫ f.T.map v ≫ f.h) = e a x v ≫ m f := by
      have hv : (L x.idx).map (e a x v) ≫ ev x = v := by
        dsimp only [ev, e]
        rw [← (adj x.idx).homEquiv_naturality_left_symm, Category.comp_id,
          Equiv.symm_apply_apply]
      dsimp only [m, e]
      dsimp only [e] at hv
      rw [← (adj y.idx).homEquiv_naturality_left, f.s.naturality_assoc,
        Functor.comp_map, ← Category.assoc (f.T.map _) (f.T.map _),
        ← f.T.map_comp, hv]
    let R : Total L ⥤ A := {
      obj := r
      map := fun f => m f
      map_id := by
        intro x
        change e (r x) x (𝟙 _ ≫ ev x ≫ 𝟙 _) = 𝟙 _
        simp [ev]
      map_comp := by
        intro x y z f g
        change m (x := x) (y := z) (f ≫ g) = m (x := x) (y := y) f ≫ m (x := y) (y := z) g
        have hn := nat (r x) (x := y) (y := z) g
          ((Change.s f).app (r x) ≫ (Change.T f).map (ev x) ≫ Change.h f)
        refine Eq.trans ?_ hn
        change e (r x) z (((Change.s g).app (r x) ≫
          (Change.T g).map ((Change.s f).app (r x))) ≫
          (Change.T g).map ((Change.T f).map (ev x)) ≫
          (Change.T g).map (Change.h f) ≫ Change.h g) = _
        simp only [Functor.map_comp, Category.assoc] }
    exact ⟨R, e, fun u x v => (adj x.idx).homEquiv_naturality_left u v, nat⟩
