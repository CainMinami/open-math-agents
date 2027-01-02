import OMAStatements.S_mo_327844_c2

open CategoryTheory OMA.S_mo_327844_c2 SimplexCategory Opposite Simplicial
noncomputable section

private def base : Closure :=
  letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  { carrier := AlgebraicClosure ℚ }

private def inclusion : SingleObj G ⥤ Closure where
  obj _ := base
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem classify : Nonempty (SingleObj G ≌ Closure) := by
  let _ : inclusion.Full := ⟨fun f => ⟨f, rfl⟩⟩
  let _ : inclusion.Faithful := ⟨fun h => h⟩
  let _ : inclusion.EssSurj := by
    constructor
    intro L
    let f := IsAlgClosure.equiv ℚ base.carrier L.carrier
    exact ⟨SingleObj.star G, ⟨⟨f, f.symm, AlgEquiv.self_trans_symm f,
      AlgEquiv.symm_trans_self f⟩⟩⟩
  let _ : inclusion.IsEquivalence := {}
  exact ⟨inclusion.asEquivalence⟩

private abbrev X := nerve Closure
private abbrev Y := SSet.toTop.obj X
private abbrev η := sSetTopAdj.homEquiv X Y (𝟙 Y)
private def cell (n : SimplexCategoryᵒᵖ) (x : X.obj n) :=
  Y.toSSetObjEquiv n (η.app n x)
private def vertex (x : X.obj (op ⦋0⦌)) : Y := cell _ x default

private theorem face {n : SimplexCategory} (x : X.obj (op n)) (f : ⦋0⦌ ⟶ n) :
    vertex (X.map f.op x) = cell _ x (stdSimplex.map f default) := by
  have h := ConcreteCategory.congr_hom (η.naturality f.op) x
  change η.app _ (X.map f.op x) = (TopCat.toSSet.obj Y).map f.op (η.app _ x) at h
  unfold vertex cell
  rw [h]
  rfl

private theorem vertices (a b : X.obj (op ⦋0⦌)) : Joined (vertex a) (vertex b) := by
  obtain ⟨L, rfl⟩ := (nerveEquiv (C := Closure)).symm.surjective a
  obtain ⟨M, rfl⟩ := (nerveEquiv (C := Closure)).symm.surjective b
  let e := nerve.edgeMk (show L ⟶ M from IsAlgClosure.equiv ℚ L.carrier M.carrier)
  have hs : X.map (δ 1 : ⦋0⦌ ⟶ ⦋1⦌).op e.edge = nerveEquiv.symm L := e.src_eq
  have ht : X.map (δ 0 : ⦋0⦌ ⟶ ⦋1⦌).op e.edge = nerveEquiv.symm M := e.tgt_eq
  conv_lhs => rw [← hs, face]
  conv_rhs => rw [← ht, face]
  exact (PathConnectedSpace.joined _ _).map (cell _ e.edge).continuous

private def origin : Y := vertex (nerveEquiv.symm base)

private theorem inComponent (n : SimplexCategoryᵒᵖ) (x : X.obj n)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1))) : Joined origin (cell n x t) := by
  let f := SimplexCategory.const ⦋0⦌ n.unop 0
  refine (vertices (nerveEquiv.symm base) (X.map f.op x)).trans ?_
  rw [face]
  exact (PathConnectedSpace.joined _ _).map (cell n x).continuous

-- Maps out of the realization are determined on its simplices by adjunction.
-- The indiscrete target makes the path-component predicate continuous.
private theorem allJoined (y : Y) : Joined origin y := by
  let _ : TopologicalSpace (ULift.{1} Prop) := ⊤
  let Z := TopCat.of (ULift.{1} Prop)
  let p : Y ⟶ Z := TopCat.ofHom ⟨fun z => ULift.up (Joined origin z), continuous_top⟩
  let q : Y ⟶ Z := TopCat.ofHom ⟨fun _ => ULift.up True, continuous_top⟩
  have h : p = q := by
    apply (sSetTopAdj.homEquiv X Z).injective
    rw [← Category.id_comp p, ← Category.id_comp q,
      sSetTopAdj.homEquiv_naturality_right, sSetTopAdj.homEquiv_naturality_right]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply (Z.toSSetObjEquiv n).injective
    apply ContinuousMap.ext
    intro t
    exact congrArg ULift.up (propext (iff_true_intro (inComponent n x t)))
  exact (show Joined origin y = True from congrArg ULift.down
    (ConcreteCategory.congr_hom h y)).mpr trivial

theorem OMA.solution : type_of% @OMA.S_mo_327844_c2.main :=
  ⟨⟨⟨origin⟩, fun x y => (allJoined x).symm.trans (allJoined y)⟩, classify⟩
